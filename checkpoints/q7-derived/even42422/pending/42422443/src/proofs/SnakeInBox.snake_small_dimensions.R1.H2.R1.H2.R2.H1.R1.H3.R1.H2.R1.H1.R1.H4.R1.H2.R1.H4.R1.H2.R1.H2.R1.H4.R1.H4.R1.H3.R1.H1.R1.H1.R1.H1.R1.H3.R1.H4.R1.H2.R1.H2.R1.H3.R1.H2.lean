import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s40027 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 7315365933) (lf 1144037463741677664) (lf 7315365933) (lf 7315365933)) (node (lf 15906480269) (lf 9297996781644673400884) (lf 15906480269) (lf 15906480269)) (node (lf 8523735147) (lf 1071933684510490636) (lf 8523735147) (lf 8523735147))) (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (node (lf 2023609) (lf 1116987275252531244) (lf 2023609) (lf 2023609)) (node (lf 1549304248956256280) (lf 98416626106394) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8389566517) (lf 7305793443383040573466) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738724379) (lf 878297595318222876) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570810925) (lf 1117002668952191000) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838175) (lf 990900781685899334) (lf 8657838175) (lf 8657838175)) (node (lf 141304224653501) (lf 1044957166320730160) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1297089471254331416) (lf 878304193998700596) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 140750441906360) (lf 9371909845535072895004) (lf 140750441906360) (lf 140750441906360)) (node (lf 9076870067985174806694) (lf 891787497708060680) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162371) (lf 8707863109667572662340) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3260753) (lf 1335435) (lf 1335435)) (node (lf 385063) (lf 810731505474502680) (lf 385063) (lf 385063)) (node (lf 184724396580942) (lf 9372081002112122585152) (lf 184724396580942) (lf 184724396580942)) (node (lf 8657952877) (lf 8707745985290935238668) (lf 8657952877) (lf 8657952877))) (node (node (lf 9731932296) (lf 107213927612460) (lf 9731932296) (lf 9731932296)) (node (lf 4362543145) (lf 963869285968166964) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 7986610224) (lf 1810525) (lf 1810525)) (node (lf 974951) (lf 1153006175592775706) (lf 974951) (lf 974951))) (node (node (lf 1946378253) (lf 878294296917508126) (lf 1946378253) (lf 1946378253)) (node (lf 106115557073053) (lf 900812294920142876) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101313244) (lf 129749620490291) (lf 15101313244) (lf 15101313244)) (node (lf 115457138711701987074490430) (lf 8781532987974186729532) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15369412777) (lf 1035935129162006586) (lf 15369412777) (lf 15369412777)) (node (lf 1630279) (lf 9298167906335885885470) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 7305793433487435923464) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326221) (lf 8707854103567829532742) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3342687) (lf 11208302727) (lf 11208302727)) (node (lf 3288703017) (lf 1026906486611935260) (lf 3288703017) (lf 3288703017)) (node (lf 121510330785989) (lf 806229004821676040) (lf 121510330785989) (lf 121510330785989)) (node (lf 7047094321) (lf 8191345237617185357836) (lf 7047094321) (lf 7047094321))) (node (node (lf 14295474329) (lf 123154967126112) (lf 14295474329) (lf 14295474329)) (node (lf 9150449853405299277976) (lf 116561655496788) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811344028) (lf 140754065293360) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153058410315186360) (lf 990895278289027120) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12684861581) (lf 878307491728326696) (lf 12684861581) (lf 12684861581)) (node (lf 8523358271) (lf 9371720694350722990108) (lf 8523358271) (lf 8523358271)) (node (lf 13134604255219359170628) (lf 1062971569863491678) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 8658083965) (lf 8560280145480326545468) (lf 8658083965) (lf 8658083965))) (node (node (lf 15503515811) (lf 1144019867797536832) (lf 15503515811) (lf 15503515811)) (node (lf 128106595147913) (lf 8486529186987256873000) (lf 128106595147913) (lf 128106595147913)) (node (lf 909419) (lf 1152996279988125704) (lf 909419) (lf 909419)) (node (lf 3277089) (lf 1153042459476590672) (lf 3277089) (lf 3277089)))) (node (node (node (lf 92919001391241) (lf 3391859) (lf 92919001391241) (lf 92919001391241)) (node (lf 1387172460931489842) (lf 1144001176435408926) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1108007568553951430) (lf 1112496869495832588) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023651) (lf 891797393312710682) (lf 2023651) (lf 2023651))) (node (node (lf 14429642899) (lf 878304192119652376) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026797) (lf 1117018061578109028) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025097375) (lf 107764152664132) (lf 123710025097375) (lf 123710025097375)) (node (lf 68726792364093) (lf 999907975236206640) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122056462254230) (lf 954870334929666092) (lf 122056462254230) (lf 122056462254230)) (node (lf 1581121) (lf 7822257242551085383708) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 630578719991365640) (lf 15906676933) (lf 15906676933)) (node (lf 8657838145) (lf 8560181070686570725444) (lf 8657838145) (lf 8657838145))) (node (node (lf 15637881001) (lf 1117009268907638868) (lf 15637881001) (lf 15637881001)) (node (lf 1679499) (lf 7084387488397454164012) (lf 1679499) (lf 1679499)) (node (lf 8389500973) (lf 7305604284502109274124) (lf 8389500973) (lf 8389500973)) (node (lf 3522869) (lf 8781695135152958406748) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155655) (lf 3227975) (lf 155655) (lf 155655)) (node (lf 59926672416781) (lf 1144039662764933220) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376005711) (lf 954873084245606452) (lf 6376005711) (lf 6376005711)) (node (lf 8523735087) (lf 846753701128798220) (lf 8523735087) (lf 8523735087))) (node (node (lf 918820095555379338) (lf 3441023) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1564839) (lf 864786795630952494) (lf 1564839) (lf 1564839)) (node (lf 6376087579) (lf 103358119960624) (lf 6376087579) (lf 6376087579)) (node (lf 16980582645) (lf 8707745992987516633114) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404369013426501156891) (lf 109961632899100) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557187765) (lf 8265105198911463276568) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510321745) (lf 1112516664597741638) (lf 6510321745) (lf 6510321745)) (node (lf 139104664395965) (lf 1062977062656868400) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1335331) (lf 963877534721294388) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 8486529180390187106332) (lf 1630403) (lf 1630403)) (node (lf 57731273498665) (lf 1044909887320358920) (lf 57731273498665) (lf 57731273498665)) (node (lf 3547567) (lf 8781695121958818873412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3277145) (lf 1597603) (lf 1597603)) (node (lf 12752117926) (lf 1116976280136253464) (lf 12752117926) (lf 12752117926)) (node (lf 14295916691) (lf 1135030264822464608) (lf 14295916691) (lf 14295916691)) (node (lf 7449944113) (lf 8117459182130410602508) (lf 7449944113) (lf 7449944113))) (node (node (lf 1269907) (lf 107214464483380) (lf 1269907) (lf 1269907)) (node (lf 8120639529) (lf 864793392700719162) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 120954265763888) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023655) (lf 8781641055673546145818) (lf 2023655) (lf 2023655))) (node (node (lf 51129237069837) (lf 109964250300446) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971885) (lf 8486258964412544385052) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 130849266335795) (lf 6913040483) (lf 6913040483)) (node (lf 141304358985919) (lf 8191246184813662093372) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 125356406538402) (lf 1144021520219095098) (lf 125356406538402) (lf 125356406538402)) (node (lf 127007486189767) (lf 8265006128515753967656) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108474212521) (lf 8781532959386884407304) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260687) (lf 8707863110767084290118) (lf 3260687) (lf 3260687)))) (node (node (node (lf 891803995751907463) (lf 3457381) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 434227) (lf 1144000076923781148) (lf 434227) (lf 434227)) (node (lf 14832804037) (lf 846775145363636232) (lf 14832804037) (lf 14832804037)) (node (lf 13577380159482652917808) (lf 9445723834631716569100) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 116558702772370) (lf 126456924602470) (lf 116558702772370) (lf 116558702772370)) (node (lf 94905178124558541550665754) (lf 126457260146790) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 103366106153020) (lf 1826911) (lf 1826911)) (node (lf 8523833403) (lf 1071960072789655600) (lf 8523833403) (lf 8523833403))) (node (node (lf 990895282651873420) (lf 1008913530189774888) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 7822203199355556839452) (lf 8523341871) (lf 8523341871)) (node (lf 15638241507) (lf 1112519965414375528) (lf 15638241507) (lf 15638241507)) (node (lf 70927023808577) (lf 8560289152679581302844) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1384489) (lf 123158725681248) (lf 1384489) (lf 1384489)) (node (lf 1044945627757707400) (lf 9372080988917983051816) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726115) (lf 9445723832432693313544) (lf 15906726115) (lf 15906726115)) (node (lf 3424553) (lf 1153043558988234832) (lf 3424553) (lf 3424553)))) (node (node (node (lf 756688309946753158) (lf 3375481) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1548469) (lf 109962438246440) (lf 1548469) (lf 1548469)) (node (lf 9076798001593970114710) (lf 135799081926668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 1044919782925008922) (lf 2056403) (lf 2056403))) (node (node (lf 7895918115861830975622) (lf 963877532842246168) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064504349) (lf 7084252369413516525592) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161194702) (lf 1044942877702815812) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672121417788) (lf 1153030364848504880) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 999903581552459926) (lf 1116999921515298860) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 70922862567473) (lf 9297996768450533867548) (lf 70922862567473) (lf 70922862567473)) (node (lf 61029942616135) (lf 8707493781512778776584) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358969569) (lf 990899676335702084) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 3959808045) (lf 1026938375871692886) (lf 3959808045) (lf 3959808045)) (node (lf 1695883) (lf 900825490133614636) (lf 1695883) (lf 1695883)) (node (lf 139104127639725) (lf 8559982881516640485388) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391803) (lf 8781713150650979549278) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (node (lf 15906218125) (lf 1135043454868357240) (lf 15906218125) (lf 15906218125)) (node (lf 7449731143) (lf 9298167921729048674362) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 8707709956493916209164) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 148439304486918) (lf 107212585435160) (lf 148439304486918) (lf 148439304486918)) (node (lf 2023591) (lf 1008901983707070510) (lf 2023591) (lf 2023591)) (node (lf 16846135515) (lf 107764152565808) (lf 16846135515) (lf 16846135515)) (node (lf 16980549861) (lf 8560181047596826542106) (lf 16980549861) (lf 16980549861))) (node (node (lf 102815008792731) (lf 963877533110681628) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399665325) (lf 7084261378811794538524) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510321745) (lf 1153030368271532102) (lf 6510321745) (lf 6510321745)) (node (lf 9445872513900345000124) (lf 1153051255569743920) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11611218083) (lf 1135014320561684532) (lf 11611218083) (lf 11611218083)) (node (lf 1459221260487139394) (lf 9372062967922403770396) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8121032805) (lf 7231970428395444469768) (lf 8121032805) (lf 8121032805)) (node (lf 3227913) (lf 990900775847329862) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3277149) (lf 4630618117) (lf 4630618117)) (node (lf 130854635823270) (lf 783712106733486108) (lf 130854635823270) (lf 130854635823270)) (node (lf 8043744303020015894674) (lf 8265105231896812109908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657936489) (lf 8781541968785162420236) (lf 8657936489) (lf 8657936489))) (node (node (lf 14161240211) (lf 107215269789760) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 109964048859200) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861148) (lf 135805256138800) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 113643749955258445950943288) (lf 8781695098869074690074) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6241624093) (lf 1116979578335592478) (lf 6241624093) (lf 6241624093)) (node (lf 9298023808194401697964) (lf 6862963500321660567580) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 1044956071842349148) (lf 15504007331) (lf 15504007331)) (node (lf 140204578824415) (lf 9445624781828193304636) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 3154452519) (lf 1008911878976176192) (lf 3154452519) (lf 3154452519)) (node (lf 127008023044231) (lf 7896161319033439420456) (lf 127008023044231) (lf 127008023044231)) (node (lf 1049465172316979368) (lf 8707754990291166740488) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162395) (lf 8781695123058330501190) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1188972293469052934) (lf 3424615) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1482931) (lf 810734804009386014) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 1112518859460280328) (lf 1761367) (lf 1761367)) (node (lf 1007715) (lf 8707908114877520871436) (lf 1007715) (lf 1007715))) (node (node (lf 2080579607) (lf 138551552508028) (lf 2080579607) (lf 2080579607)) (node (lf 138001528610971) (lf 1008922874427998292) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825364418591) (lf 1112516663926652988) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980598971) (lf 990899676335603760) (lf 16980598971) (lf 16980598971))) (node (node (lf 253975) (lf 1135014319756378152) (lf 253975) (lf 253975)) (node (lf 12953575583) (lf 9297942725255005323292) (lf 12953575583) (lf 12953575583)) (node (lf 134706081112293) (lf 1071986465699643500) (lf 134706081112293) (lf 134706081112293)) (node (lf 8658067577) (lf 8707908141265799938108) (lf 8658067577) (lf 8658067577))) (node (node (lf 10920940892388331929608) (lf 136352865214584) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 745551) (lf 7822203208151649861676) (lf 745551) (lf 745551)) (node (lf 1126030764565946594) (lf 8707908112678497615880) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3195179) (lf 1071986461069115472) (lf 3195179) (lf 3195179)))) (node (node (node (lf 900812294652559497) (lf 3473785) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 466983) (lf 783720902826508332) (lf 466983) (lf 466983)) (node (lf 8120967255) (lf 1071933684510515212) (lf 8120967255) (lf 8120967255)) (node (lf 9224480056518695862450) (lf 7305757414586021543962) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 204809) (lf 1116999920173121560) (lf 204809) (lf 204809)) (node (lf 68723570860061) (lf 900818891721572376) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918370892693662) (lf 1112518863486812228) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768189) (lf 129749620490288) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 4362330137) (lf 878300895061114926) (lf 4362330137) (lf 4362330137)) (node (lf 96718788228421268288241712) (lf 1026930676673052700) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108608643271) (lf 6936669400828223897608) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751809) (lf 1071964470836330564) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1342130966965370924) (lf 1144031966183538774) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1794187) (lf 1026930677746794540) (lf 1794187) (lf 1794187)) (node (lf 139104127393965) (lf 846753699786522636) (lf 139104127393965) (lf 139104127393965)) (node (lf 3408193) (lf 9445804952201567518828) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 401455) (lf 1144052856904466556) (lf 401455) (lf 401455)) (node (lf 909391) (lf 9298167925027583557696) (lf 909391) (lf 909391)) (node (lf 1144045712696787118) (lf 882782498147827724) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 9731932296) (lf 107212988088350) (lf 9731932296) (lf 9731932296)) (node (lf 4362543157) (lf 837768496401563700) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 108859637678128) (lf 14967070875) (lf 14967070875)) (node (lf 16443547829) (lf 999883785980477466) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043618172539944263818) (lf 1116999920441557020) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100906021021) (lf 8264852999531353325596) (lf 139100906021021) (lf 139100906021021)) (node (lf 1056865) (lf 122057803939920) (lf 1056865) (lf 1056865)) (node (lf 2089087) (lf 8117450201319434911804) (lf 2089087) (lf 2089087))) (node (node (lf 15369347235) (lf 109964250529850) (lf 15369347235) (lf 15369347235)) (node (lf 954875284611965122) (lf 8265006123018195828766) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 136904835916005) (lf 8191201120230085984264) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195149) (lf 1071965570347958342) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3211615) (lf 188423) (lf 188423)) (node (lf 35737416622121) (lf 109961632940060) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241820741) (lf 9298276029010826690656) (lf 6241820741) (lf 6241820741)) (node (lf 8657936433) (lf 1044912086343876620) (lf 8657936433) (lf 8657936433))) (node (node (lf 12147990675) (lf 116557897359444) (lf 12147990675) (lf 12147990675)) (node (lf 16711688377) (lf 1026926277821235264) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 135805658841136) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315284712) (lf 9445804907121590779930) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14832345243) (lf 878296496611885096) (lf 14832345243) (lf 14832345243)) (node (lf 1564735) (lf 8412490002516081475612) (lf 1564735) (lf 1564735)) (node (lf 59930430971973) (lf 1071977669606621276) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881521099733975230) (lf 1062952873400860732) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11745435815) (lf 1116998270033264704) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 9150548923247225389096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 999873890375827464) (lf 1925227) (lf 1925227)) (node (lf 3326235) (lf 999920069864292432) (lf 3326235) (lf 3326235)))) (node (node (node (lf 110510650499207) (lf 3408241) (lf 110510650499207) (lf 110510650499207)) (node (lf 1482805) (lf 963857191340261406) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 1112473779751305228) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007267) (lf 9445795892225754628108) (lf 2007267) (lf 2007267))) (node (node (lf 10671562903) (lf 878288798956634136) (lf 10671562903) (lf 10671562903)) (node (lf 1126003273486450842) (lf 1035951069262037088) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025195735) (lf 1071960072789655603) (lf 123710025195735) (lf 123710025195735)) (node (lf 16846119099) (lf 1071964470836232240) (lf 16846119099) (lf 16846119099))) (node (node (lf 6375596059) (lf 837764098019508268) (lf 6375596059) (lf 6375596059)) (node (lf 17114325179) (lf 8264952078723155656732) (lf 17114325179) (lf 17114325179)) (node (lf 16443580645) (lf 5682227753418909384712) (lf 16443580645) (lf 16443580645)) (node (lf 70926889394241) (lf 9445804925813288452156) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11342766217) (lf 963886881576763476) (lf 11342766217) (lf 11342766217)) (node (lf 1695949) (lf 7084360466799689891884) (lf 1695949) (lf 1695949)) (node (lf 7315742765) (lf 9445804897225986129928) (lf 7315742765) (lf 7315742765)) (node (lf 3375413) (lf 8707863122861712195676) (lf 3375413) (lf 3375413)))) (node (node (node (lf 147336437276676) (lf 3375485) (lf 147336437276676) (lf 147336437276676)) (node (lf 1515699) (lf 109962706681900) (lf 1515699) (lf 1515699)) (node (lf 6510256153) (lf 98416625844250) (lf 6510256153) (lf 6510256153)) (node (lf 8121131093) (lf 8560136011600552755226) (lf 8121131093) (lf 8121131093))) (node (node (lf 101165338640520) (lf 756690508633669660) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221912093) (lf 8265006119719660945432) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332690051153) (lf 1153029268759904324) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719085) (lf 1044956066809086000) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509797401) (lf 1116999921649516590) (lf 6509797401) (lf 6509797401)) (node (lf 1153027620231151800) (lf 8412670146501176623132) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407143297191) (lf 8191047997842755108872) (lf 131407143297191) (lf 131407143297191)) (node (lf 1157564759124410560) (lf 8707854102468317904964) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 4094042157) (lf 1117015865977405536) (lf 4094042157) (lf 4094042157)) (node (lf 15906480325) (lf 9371954890327439704108) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930401964) (lf 990868890009862156) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 7315234829) (lf 1035953271707844708) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472097415308) (lf 900825490670485556) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449960495) (lf 1152998479011119116) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564851) (lf 1135001673762045996) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 990890334647713818) (lf 1794139) (lf 1794139)) (node (lf 7852564565) (lf 882790194729222170) (lf 7852564565) (lf 7852564565))) (node (node (lf 50031738740763) (lf 878300893853155356) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570810909) (lf 7896161310237346398232) (lf 68723570810909) (lf 68723570810909)) (node (lf 794719) (lf 1112510067527876678) (lf 794719) (lf 794719)) (node (lf 141304224522429) (lf 1062971565098647600) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1297089473536049180) (lf 878307492533633076) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 565315) (lf 9150593952646429409308) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 74772159791112) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 8781650085962545086532) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3293521) (lf 1597579) (lf 1597579)) (node (lf 516143) (lf 864774701003046936) (lf 516143) (lf 516143)) (node (lf 5839167571) (lf 1008923977697722454) (lf 5839167571) (lf 5839167571)) (node (lf 7449976913) (lf 8781532961585907662860) (lf 7449976913) (lf 7449976913))) (node (node (lf 1204243) (lf 95667176431662) (lf 1204243) (lf 1204243)) (node (lf 4362543129) (lf 1008905282241953844) (lf 4362543129) (lf 4362543129)) (node (lf 51133398294557) (lf 16576544816) (lf 51133398294557) (lf 51133398294557)) (node (lf 974935) (lf 8191345245313766752282) (lf 974935) (lf 974935))) (node (node (lf 4093878299) (lf 783713205909569566) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472877) (lf 7822176177757792567324) (lf 139101174472877) (lf 139101174472877)) (node (lf 140752589668572) (lf 129754385449040) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457101795695841518534718) (lf 9445615774628938547260) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15369412781) (lf 1116999922454822970) (lf 15369412781) (lf 15369412781)) (node (lf 12027664488512300269574) (lf 9371954882630858309662) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608430249) (lf 882780299124572168) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162383) (lf 8781641079862801956934) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355786375) (lf 3375461) (lf 13355786375) (lf 13355786375)) (node (lf 4362477613) (lf 1035913685866692636) (lf 4362477613) (lf 4362477613)) (node (lf 14832804051) (lf 1112473779482869768) (lf 14832804051) (lf 14832804051)) (node (lf 8657707057) (lf 8560280119092047478796) (lf 8657707057) (lf 8657707057))) (node (node (lf 14295670937) (lf 123158389719136) (lf 14295670937) (lf 14295670937)) (node (lf 1531963) (lf 117661167124566) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 882808893070671932) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056315) (lf 999902477677985840) (lf 2056315) (lf 2056315))) (node (node (lf 14832345229) (lf 109964250382376) (lf 14832345229) (lf 14832345229)) (node (lf 4228341791) (lf 6862972507520915324956) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418583777348) (lf 1071978769118249054) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 70927023841345) (lf 8707854098070271393852) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11745419399) (lf 1144021520621748288) (lf 11745419399) (lf 11745419399)) (node (lf 128106595131529) (lf 9150611973642008690728) (lf 128106595131529) (lf 128106595131529)) (node (lf 876643) (lf 8560280116893024223240) (lf 876643) (lf 876643)) (node (lf 3326241) (lf 1044957166320730192) (lf 3326241) (lf 3326241)))) (node (node (node (lf 110511187435657) (lf 3424627) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685090997) (lf 774711504548495400) (lf 12685090997) (lf 12685090997)) (node (lf 1108007568553951382) (lf 891811141905858572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023635) (lf 84667764441114) (lf 2023635) (lf 2023635))) (node (node (lf 10671546503) (lf 878307490654584856) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026781) (lf 1135043455203901560) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862815) (lf 1112510067393658948) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419804) (lf 1044943972181000240) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 999903581552459926) (lf 1008900883859898412) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592305) (lf 8264979100320919928860) (lf 4362592305) (lf 4362592305)) (node (lf 16443547845) (lf 8117197971152999383048) (lf 16443547845) (lf 16443547845)) (node (lf 141304359002361) (lf 8707755023276515573828) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15637749897) (lf 1135023667417153620) (lf 15637749897) (lf 15637749897)) (node (lf 1695939) (lf 900822191598682156) (lf 1695939) (lf 1695939)) (node (lf 68726792429613) (lf 693631313797922828) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359031) (lf 9445777921807710224476) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286727) (lf 3260743) (lf 286727) (lf 286727)) (node (lf 59927477723149) (lf 1117019164512288870) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449747535) (lf 9298167918430513791028) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 8117414146134136815628) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828891648401546) (lf 3473791) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1564823) (lf 109962840899630) (lf 1564823) (lf 1564823)) (node (lf 8255135771) (lf 103366105989168) (lf 8255135771) (lf 8255135771)) (node (lf 16712114405) (lf 8781532969282489057306) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404369013426366930962) (lf 109964250284060) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557187757) (lf 9150548914451132366872) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838173) (lf 1062958375723958342) (lf 8657838173) (lf 8657838173)) (node (lf 139104127525053) (lf 1071984262045827120) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368227) (lf 1026927929504596020) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 9150611967044938924060) (lf 1728707) (lf 1728707)) (node (lf 8121032807) (lf 1062924286098276360) (lf 8121032807) (lf 8121032807)) (node (lf 3383707) (lf 9445777908613570691140) (lf 3383707) (lf 3383707)))) (node (node (node (lf 873787397950750854) (lf 3178845) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 130854635823270) (lf 711654512695427100) (lf 130854635823270) (lf 130854635823270)) (node (lf 14698602707) (lf 1035953272043389028) (lf 14698602707) (lf 14698602707)) (node (lf 8657952849) (lf 8191246158425383026700) (lf 8657952849) (lf 8657952849))) (node (node (lf 1728659) (lf 102264246198330) (lf 1728659) (lf 1728659)) (node (lf 8120639513) (lf 109963646206010) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 135804450734128) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023639) (lf 8560289133987883630618) (lf 2023639) (lf 2023639))) (node (node (lf 51131384569883) (lf 963877533244899358) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971869) (lf 9150341751067296202780) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 130853897093200) (lf 15504023779) (lf 15504023779)) (node (lf 141304358887647) (lf 8560181066288524214332) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125356406571170) (lf 109964250579008) (lf 125356406571170) (lf 125356406571170)) (node (lf 127008023060679) (lf 1026930677478359080) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835670185) (lf 9445615746041636225032) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293455) (lf 8781650087062056714310) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (node (lf 483379) (lf 756691608480841758) (lf 483379) (lf 483379)) (node (lf 16443482325) (lf 98415418146824) (lf 16443482325) (lf 16443482325)) (node (lf 13577380158383141290032) (lf 8560289126291302236172) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 116560313385106) (lf 136349106659448) (lf 116560313385106) (lf 116560313385106)) (node (lf 105016045559963) (lf 136352864796792) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 135802303152188) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114833147) (lf 1153024867290284080) (lf 17114833147) (lf 17114833147))) (node (node (lf 1302559) (lf 1026927928699289640) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 8264925057125391384604) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681093) (lf 1153049059969204328) (lf 130307497681093) (lf 130307497681093)) (node (lf 8658083937) (lf 8707863105269526151228) (lf 8658083937) (lf 8658083937))) (node (node (lf 26940786663433) (lf 125357748936804) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044945627757707400) (lf 6641611587432091074604) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846266603) (lf 8707863076682223829000) (lf 16846266603) (lf 16846266603)) (node (lf 3457321) (lf 1062977062656868432) (lf 3457321) (lf 3457321)))) (node (node (node (lf 900803498022609030) (lf 3408249) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16443220149) (lf 1008898685172187176) (lf 16443220149) (lf 16443220149)) (node (lf 6510272597) (lf 990890333708189708) (lf 6510272597) (lf 6510272597)) (node (lf 2056371) (lf 1062934181702926362) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 1008913529116033048) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 8264843990133075312664) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265145767599913156766) (lf 1112516664463523908) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792886373586534460) (lf 120952453726256) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2080612377) (lf 1135001673426501676) (lf 2080612377) (lf 2080612377)) (node (lf 8657575997) (lf 8265006121918684200988) (lf 8657575997) (lf 8657575997)) (node (lf 108203214782563847118798918) (lf 8781280757807751200776) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 141304358969537) (lf 999906875724660804) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 7181131823) (lf 1035945575126450262) (lf 7181131823) (lf 7181131823)) (node (lf 1794243) (lf 8265006130714777223212) (lf 1794243) (lf 1794243)) (node (lf 139104127590605) (lf 8707556834106585333772) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309885) (lf 9445795937305731367006) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 548899) (lf 548899)) (node (lf 130304812884109) (lf 1135043458626453624) (lf 130304812884109) (lf 130304812884109)) (node (lf 647239) (lf 1008916280579457088) (lf 647239) (lf 647239)) (node (lf 1144045712696983758) (lf 8781496932788888633356) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 148439304617990) (lf 85771571781660) (lf 148439304617990) (lf 148439304617990)) (node (lf 2023575) (lf 1026916382216585262) (lf 2023575) (lf 2023575)) (node (lf 14832853147) (lf 135802839924784) (lf 14832853147) (lf 14832853147)) (node (lf 16980549845) (lf 8707755000186771390490) (lf 16980549845) (lf 16980549845))) (node (node (lf 120407194837147) (lf 1008892087766876188) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100906021045) (lf 900806797361922076) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838173) (lf 1153057307581481030) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513899808129212) (lf 1153052355081388080) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12148088995) (lf 1144021519816441908) (lf 12148088995) (lf 12148088995)) (node (lf 1459212463387459588) (lf 6420241643651337650206) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047258153) (lf 7305757404690416893960) (lf 7047258153) (lf 7047258153)) (node (lf 3260681) (lf 999907975236288582) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3293533) (lf 1105927) (lf 1105927)) (node (lf 26941189365801) (lf 810733704497758236) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 9150548947436481200212) (lf 1744981) (lf 1744981)) (node (lf 7315726417) (lf 9445624755439914237964) (lf 7315726417) (lf 7315726417))) (node (node (lf 10537345171) (lf 13422952587) (lf 10537345171) (lf 10537345171)) (node (lf 16711622837) (lf 954868683783176256) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441811996) (lf 129754385449008) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141303956283625) (lf 9445777885523826507802) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569869) (lf 1116999920575774750) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401697948) (lf 7084324429206577840156) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8634112179769926238370) (lf 1112516666074136668) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 140204578824383) (lf 990895278289190972) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6912548903) (lf 1008913531800387648) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489772093634) (lf 8265096200508301541416) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9150634525732254580904) (lf 8781541966586139164680) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195163) (lf 9445777909713082318918) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188972293469052932) (lf 3195245) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1532083) (lf 837756401773658142) (lf 1532083) (lf 1532083)) (node (lf 5839151175) (lf 1153019920025387016) (lf 5839151175) (lf 5839151175)) (node (lf 111830139851395718072385586) (lf 8781695091172493295628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838675991) (lf 139647641542782) (lf 5838675991) (lf 5838675991)) (node (lf 855787295844221082) (lf 1008923973939626070) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664186958) (lf 1062952873400696883) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816731) (lf 999906875724562480) (lf 17114816731) (lf 17114816731))) (node (node (lf 516127) (lf 1144021519011135528) (lf 516127) (lf 516127)) (node (lf 17114341567) (lf 6862999529118679597084) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132933) (lf 1153051258992459884) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889590849) (lf 9445777904215524180028) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10920940896786378440712) (lf 138551888011388) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 876623) (lf 8264925065921484406828) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 8781695088973470040072) (lf 1941613) (lf 1941613)) (node (lf 3309867) (lf 1153051255569743952) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1155211) (lf 3539321) (lf 1155211) (lf 1155211)) (node (lf 417831) (lf 810742500590780460) (lf 417831) (lf 417831)) (node (lf 6510272537) (lf 1071955127001006092) (lf 6510272537) (lf 6510272537)) (node (lf 2007157) (lf 846761397710192666) (lf 2007157) (lf 2007157))) (node (node (lf 466969) (lf 1134990678310223896) (lf 466969) (lf 466969)) (node (lf 35738221977645) (lf 7822230218754297856024) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371950412022486253726) (lf 1071964470836232243) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067180253) (lf 130849266335792) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6509813785) (lf 878307492130979886) (lf 6509813785) (lf 6509813785)) (node (lf 141300197744829) (lf 1117002669220626460) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407277777095) (lf 7231817306008113594376) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224555201) (lf 1153029265336959044) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1342130966965354530) (lf 1026943873429831776) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1925259) (lf 1035937877001551916) (lf 1925259) (lf 1925259)) (node (lf 1135037413930598604) (lf 882782497342357516) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 7449485359) (lf 702645114417414168) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 9371954901322555981888) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712428351662) (lf 8117450174931155845132) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9731932296) (lf 92368641548328) (lf 9731932296) (lf 9731932296)) (node (lf 3825639465) (lf 864790094165835828) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 135802974158896) (lf 14698569883) (lf 14698569883)) (node (lf 16443416757) (lf 1044919782925271066) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043618171440365453450) (lf 1134992877333479452) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557138605) (lf 9150296715071022415900) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838161) (lf 135804584968272) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711704186634747998) (lf 8191237177614407335996) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 15369412771) (lf 963877535123947578) (lf 15369412771) (lf 15369412771)) (node (lf 1026932878649893058) (lf 963880282023968798) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108608659657) (lf 8707709954294892953608) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244301) (lf 1153030364848586822) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3244383) (lf 319495) (lf 319495)) (node (lf 3288719401) (lf 954848892573876252) (lf 3288719401) (lf 3288719401)) (node (lf 7852499029) (lf 9372063005305799114848) (lf 7852499029) (lf 7852499029)) (node (lf 7315529777) (lf 1062926485121794060) (lf 7315529777) (lf 7315529777))) (node (node (lf 14295474323) (lf 116561319952468) (lf 14295474323) (lf 14295474323)) (node (lf 12416524441) (lf 1116998270368809024) (lf 12416524441) (lf 12416524441)) (node (lf 139103053717661) (lf 140746078707760) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445854497302812360888) (lf 882808885621522480) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386186381) (lf 878297596123529256) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592315) (lf 8486276978811053899804) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076773038304280644) (lf 1153042462899437660) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9408965512754617893054) (lf 1071960072789819452) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11342766215) (lf 1116999922857476160) (lf 11342766215) (lf 11342766215)) (node (lf 8486466157489704943750) (lf 9150593959243499175976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 1044909887320621064) (lf 7449976939) (lf 7449976939)) (node (lf 3178785) (lf 1044956066809086032) (lf 3178785) (lf 3178785)))) (node (node (node (lf 92919001325703) (lf 3441009) (lf 92919001325703) (lf 92919001325703)) (node (lf 1387141674337476658) (lf 1008893187614048286) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 122609976631447) (lf 98415686320140) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007251) (lf 9445804899425009385484) (lf 2007251) (lf 2007251))) (node (node (lf 10268893319) (lf 878294296514854936) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998078618) (lf 1117015862554853472) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025195679) (lf 1153024870713393212) (lf 123710025195679) (lf 123710025195679)) (node (lf 9372081034554964132026) (lf 1153029265336860720) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218076311) (lf 878304193461829676) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819226783) (lf 9297969746852769595420) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 630578717843881992) (lf 15638241477) (lf 15638241477)) (node (lf 8658034785) (lf 891820483728162884) (lf 8658034785) (lf 8658034785))) (node (node (lf 15637749927) (lf 1008922877850550356) (lf 15637749927) (lf 15637749927)) (node (lf 1679555) (lf 900818893063749676) (lf 1679555) (lf 1679555)) (node (lf 68726792478821) (lf 693631311650439180) (lf 68726792478821) (lf 68726792478821)) (node (lf 3391797) (lf 8781650099156684619868) (lf 3391797) (lf 3391797)))) (node (node (node (lf 147337511018500) (lf 3391869) (lf 147337511018500) (lf 147337511018500)) (node (lf 1564857) (lf 963864887921655852) (lf 1564857) (lf 1564857)) (node (lf 8120868889) (lf 135800021188634) (lf 8120868889) (lf 8120868889)) (node (lf 8121131061) (lf 8707709964190497603610) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 878294296783290396) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 9298023787849274884120) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010329693) (lf 1153057307447263300) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719069) (lf 1062970465587003440) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6510092317) (lf 1135014320159031342) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231151800) (lf 9150539909450900865052) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266394310) (lf 8707556831907562078216) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1157564759124213952) (lf 8781641078763290329156) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 3288702989) (lf 1135030260728823904) (lf 3288702989) (lf 3288702989)) (node (lf 13758931085) (lf 9372062976718496792620) (lf 13758931085) (lf 13758931085)) (node (lf 9298226494919463764140) (lf 999876089398820876) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195205))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (node (lf 33538393350157) (lf 1117018065000661092) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 8265006135112823734324) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 7231970430594467725324) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466535) (lf 810743600102408238) (lf 1466535) (lf 1466535)) (node (lf 6376104027) (lf 1071941381091909658) (lf 6376104027) (lf 6376104027)) (node (lf 7852564533) (lf 8117450182627737239578) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404224882845128286226) (lf 837755301926486044) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570745373) (lf 8265096191712208519192) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010329681) (lf 999907980940656710) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664527069) (lf 1071978764487606320) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1297089473536049176) (lf 109964250480692) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 581699) (lf 9298167905236374257692) (lf 581699) (lf 581699)) (node (lf 7047274597) (lf 990866690986606600) (lf 7047274597) (lf 7047274597)) (node (lf 3252619) (lf 9445732872617296904260) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 909359) (lf 109961364504600) (lf 909359) (lf 909359)) (node (lf 14430150867) (lf 1117010368754810966) (lf 14430150867) (lf 14430150867)) (node (lf 7449976881) (lf 9445615748240659480588) (lf 7449976881) (lf 7449976881))) (node (node (lf 10109185075051814371347) (lf 107214061830190) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 8120705081) (lf 1116991673299042356) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 120952453488688) (lf 68725987057749) (lf 68725987057749)) (node (lf 2040055) (lf 8560280126788628873242) (lf 2040055) (lf 2040055))) (node (node (lf 6241361947) (lf 878300893987373086) (lf 6241361947) (lf 6241361947)) (node (lf 139101174472861) (lf 8264898035527627112476) (lf 139101174472861) (lf 139101174472861)) (node (lf 17181712606) (lf 129750358917200) (lf 17181712606) (lf 17181712606)) (node (lf 141304358985967) (lf 891816085681651772) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 98967590600866) (lf 1135009370007896122) (lf 98967590600866) (lf 98967590600866)) (node (lf 12027736546106338197510) (lf 7084324435803647606824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899593) (lf 8117450172732132589576) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211535) (lf 9445723866517553774662) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355901063) (lf 3391845) (lf 13355901063) (lf 13355901063)) (node (lf 4362477609) (lf 1116978479159509020) (lf 4362477609) (lf 4362477609)) (node (lf 14295916741) (lf 98415417884680) (lf 14295916741) (lf 14295916741)) (node (lf 13577380159482921549904) (lf 8707854071681992327180) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 14295670941) (lf 125353990381668) (lf 14295670941) (lf 14295670941)) (node (lf 4094124059) (lf 123158725263456) (lf 4094124059) (lf 4094124059)) (node (lf 9298154428528259072156) (lf 1112496872717058108) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8523849851) (lf 1044938474622779440) (lf 8523849851) (lf 8523849851))) (node (node (lf 14832607389) (lf 954870334661230632) (lf 14832607389) (lf 14832607389)) (node (lf 8523341883) (lf 7084333436405832597532) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132963) (lf 1062977067421630568) (lf 130307766132963) (lf 130307766132963)) (node (lf 8658083961) (lf 8781641074365243818044) (lf 8658083961) (lf 8658083961))) (node (node (lf 15503581351) (lf 116561655914580) (lf 15503581351) (lf 15503581351)) (node (lf 127556839325892) (lf 9150620980841263448104) (lf 127556839325892) (lf 127556839325892)) (node (lf 1007723) (lf 8707854069482969071624) (lf 1007723) (lf 1007723)) (node (lf 3375401) (lf 1062971565098647632) (lf 3375401) (lf 3375401)))) (node (node (node (lf 110512261177481) (lf 3539315) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685090997) (lf 783718703803252776) (lf 12685090997) (lf 12685090997)) (node (lf 1108003719927611542) (lf 1112497969007476748) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023603) (lf 990876586591256602) (lf 2023603) (lf 2023603))) (node (node (lf 14429708439) (lf 109964250251288) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311931) (lf 1144050654458658936) (lf 68723839311931) (lf 68723839311931)) (node (lf 122610245099679) (lf 999906881429028932) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852675792889672658419772) (lf 1062958370958917680) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122058542669978) (lf 1026927928967725100) (lf 122058542669978) (lf 122058542669978)) (node (lf 4362575929) (lf 8412553052910864777244) (lf 4362575929) (lf 4362575929)) (node (lf 9003074085041039229124) (lf 8190984947447971807240) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304359002337) (lf 8781541999571487998020) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 128105521160329) (lf 1144030866671910996) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794255) (lf 8264979109117012951084) (lf 1794255) (lf 1794255)) (node (lf 13429788191944845590572) (lf 8117261023746805940236) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424567) (lf 8781713149551467921500) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 12684992653) (lf 1135033563021803622) (lf 12684992653) (lf 12684992653)) (node (lf 663631) (lf 8265006138411358617658) (lf 663631) (lf 663631)) (node (lf 131407411994799) (lf 8191201122429109239820) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 918828892453707914) (lf 3539327) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 2023615) (lf 954858788178526254) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 103362079457328) (lf 14967087323) (lf 14967087323)) (node (lf 16712114389) (lf 9445615755937240875034) (lf 16712114389) (lf 16712114389))) (node (node (lf 10404369013426501148690) (lf 954848892238331932) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115557187741) (lf 9150593950447406153752) (lf 106115557187741) (lf 106115557187741)) (node (lf 794717) (lf 1112518863621029958) (lf 794717) (lf 794717)) (node (lf 9445872513900345131228) (lf 1153049056546455600) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1859747) (lf 1035935128759353396) (lf 1859747) (lf 1859747)) (node (lf 1859779) (lf 9298185919634883772444) (lf 1859779) (lf 1859779)) (node (lf 7047274537) (lf 1071931485487235080) (lf 7047274537) (lf 7047274537)) (node (lf 3178761) (lf 8781713136357328388164) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3195229) (lf 872488965) (lf 872488965)) (node (lf 15973343398) (lf 756690508969213980) (lf 15973343398) (lf 15973343398)) (node (lf 14430134419) (lf 1117018065336205412) (lf 14430134419) (lf 14430134419)) (node (lf 8657952817) (lf 8560181039900245147660) (lf 8657952817) (lf 8657952817))) (node (node (lf 10403111059) (lf 107214867136570) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 1008908580776837178) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861204) (lf 122057803939888) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2039929) (lf 8707863086577828479002) (lf 2039929) (lf 2039929))) (node (node (lf 4093878285) (lf 1008893187278503966) (lf 4093878285) (lf 4093878285)) (node (lf 139100905906333) (lf 6420241642551826022428) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369789603) (lf 135805658841168) (lf 15369789603) (lf 15369789603)) (node (lf 141304358887615) (lf 8707755018878469062716) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125356406571176) (lf 954870336271843392) (lf 125356406571176) (lf 125356406571176)) (node (lf 118210990497927) (lf 1035937876733116456) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117020816129425608) (lf 891787498379329544) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326223) (lf 9445732873716808532038) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1188963496369373188) (lf 3359079) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 417827) (lf 774706006990356510) (lf 417827) (lf 417827)) (node (lf 16443416773) (lf 135798813491208) (lf 16443416773) (lf 16443416773)) (node (lf 1007733) (lf 8707863078881247084556) (lf 1007733) (lf 1007733))) (node (node (lf 116560313417874) (lf 136352529252472) (lf 116560313417874) (lf 116560313417874)) (node (lf 138001528627387) (lf 138551888052348) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332690001951) (lf 990895284127760444) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599019) (lf 891820483057057840) (lf 16980599019) (lf 16980599019))) (node (node (lf 253979) (lf 1035935127954047016) (lf 253979) (lf 253979)) (node (lf 12953575611) (lf 8412499009715336232988) (lf 12953575611) (lf 12953575611)) (node (lf 15906676963) (lf 1153057309863182440) (lf 15906676963) (lf 15906676963)) (node (lf 8658083905) (lf 8781650081564498575420) (lf 8658083905) (lf 8658083905))) (node (node (lf 57727649128457) (lf 126457260564582) (lf 57727649128457) (lf 57727649128457)) (node (lf 127556839325832) (lf 6862972516317008347180) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943843) (lf 8781650052977196253192) (lf 16040943843) (lf 16040943843)) (node (lf 3522857) (lf 1071984262045827152) (lf 3522857) (lf 3522857)))) (node (node (node (lf 900812294115631238) (lf 3424633) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16443220149) (lf 1026913083681701928) (lf 16443220149) (lf 16443220149)) (node (lf 8120885333) (lf 1044933529236733964) (lf 8120885333) (lf 8120885333)) (node (lf 1859795) (lf 1071941381091885082) (lf 1859795) (lf 1859795))) (node (node (lf 204823) (lf 1026927927625547800) (lf 204823) (lf 204823)) (node (lf 33539064438813) (lf 6862999526919656341528) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161194654) (lf 1062957271447273523) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768237) (lf 122052099571760) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 4362330141) (lf 1135014320024813612) (lf 4362330141) (lf 4362330141)) (node (lf 4362543153) (lf 9298023790048298139676) (lf 4362543153) (lf 4362543153)) (node (lf 108203214782563847118798886) (lf 9445363544462503018504) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358772929) (lf 1044942872669454404) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1342104577880981538) (lf 1117010368419266646) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925315) (lf 9298023798844391161900) (lf 1925315) (lf 1925315)) (node (lf 139104127590573) (lf 8781343810401557757964) (lf 139104127590573) (lf 139104127590573)) (node (lf 3350935) (lf 8781713156148537688168) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9518817198302440767492) (lf 3260747) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129754989961356) (lf 1144050654123114616) (lf 129754989961356) (lf 129754989961356)) (node (lf 7449862223) (lf 8265105220901695832128) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696983726) (lf 9445579719443640451084) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 148439304618014) (lf 107212853870620) (lf 148439304618014) (lf 148439304618014)) (node (lf 9076653869361316282518) (lf 1035923581471342638) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 108856349188144) (lf 14967070931) (lf 14967070931)) (node (lf 16980549813) (lf 8781541976481743814682) (lf 16980549813) (lf 16980549813))) (node (node (lf 6862900449933387776138) (lf 1008913529384468508) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399599773) (lf 7822131141761518780444) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838161) (lf 120958292295760) (lf 8657838161) (lf 8657838161)) (node (lf 9335178535360133824700) (lf 7305793462074738245692) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15369314467) (lf 864793392365174842) (lf 15369314467) (lf 15369314467)) (node (lf 1459221259480481796) (lf 8264916051025648255006) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500738601) (lf 846751502105542664) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326217) (lf 1044943972181082182) (lf 3326217) (lf 3326217)))) (node (node (node (lf 73735) (lf 3342685) (lf 73735) (lf 73735)) (node (lf 35737416622125) (lf 837755302262030364) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241820755) (lf 9150593983432754987092) (lf 6241820755) (lf 6241820755)) (node (lf 7315726385) (lf 990868890010124300) (lf 7315726385) (lf 7315726385))) (node (node (lf 12147957907) (lf 13422952515) (lf 12147957907) (lf 12147957907)) (node (lf 12953526441) (lf 963875883037933632) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218709) (lf 135805524607024) (lf 139103322218709) (lf 139103322218709)) (node (lf 136905641238713) (lf 8781713113267584204826) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361549) (lf 1134993976845107230) (lf 10537361549) (lf 10537361549)) (node (lf 9298010295745849426076) (lf 900814493943431196) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876069) (lf 1062970470351863900) (lf 1876069) (lf 1876069)) (node (lf 140203773386943) (lf 999902477678149692) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6912598055) (lf 1026927930309902400) (lf 6912598055) (lf 6912598055)) (node (lf 7896134315035445444742) (lf 9150539916047970631720) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129196200) (lf 9445624753240890982408) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3277083) (lf 8781713137456840015942) (lf 3277083) (lf 3277083)))) (node (node (node (lf 84122371432583) (lf 3285391) (lf 84122371432583) (lf 84122371432583)) (node (lf 1466531) (lf 864777999537930270) (lf 1466531) (lf 1466531)) (node (lf 6376054855) (lf 1153057303420731400) (lf 6376054855) (lf 6376054855)) (node (lf 2023669) (lf 9445777877827245113356) (lf 2023669) (lf 2023669))) (node (node (lf 5838725143) (lf 139651064135806) (lf 5838725143) (lf 5838725143)) (node (lf 1126004373065261234) (lf 1144031962760986710) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105784551419033653416149022) (lf 1062952878165819452) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816699) (lf 1044942872669356080) (lf 17114816699) (lf 17114816699))) (node (node (lf 778271) (lf 878297596391964716) (lf 778271) (lf 778271)) (node (lf 12819325103) (lf 7084360458003596869660) (lf 12819325103) (lf 12819325103)) (node (lf 15906709733) (lf 1153052358504087662) (lf 15906709733) (lf 15906709733)) (node (lf 8658067553) (lf 8781713131959281877052) (lf 8658067553) (lf 8658067553))) (node (node (lf 89464347826477860678582280) (lf 138551888470140) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 876635) (lf 9297942734051098345516) (lf 876635) (lf 876635)) (node (lf 7315742821) (lf 8781713103371979554824) (lf 7315742821) (lf 7315742821)) (node (lf 3326251) (lf 1153052355081388112) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 516135) (lf 837764098355052588) (lf 516135) (lf 516135)) (node (lf 8120885273) (lf 1153019920293822476) (lf 8120885273) (lf 8120885273)) (node (lf 8389599349) (lf 8117414153830718210074) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893321) (lf 1135014318682636312) (lf 10268893321) (lf 10268893321)) (node (lf 35738221977629) (lf 9150395792063801491480) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 1071964475467087940) (lf 1843297) (lf 1843297)) (node (lf 139105067180221) (lf 140746078945328) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6510092319) (lf 109964250431534) (lf 6510092319) (lf 6510092319)) (node (lf 141300197728441) (lf 1135017067730141212) (lf 141300197728441) (lf 141300197728441)) (node (lf 131407277777063) (lf 693629114774667272) (lf 131407277777063) (lf 131407277777063)) (node (lf 141303956119745) (lf 8191345268403510935620) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1342130966965370914) (lf 1035951072684589152) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8634058124478226382986) (lf 1117002670294368300) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1135037413930598572) (lf 891789696731316236) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 774702708455473176) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 9298276011418640646208) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 8191237151226128269324) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1187980) (lf 107213659177000) (lf 1187980) (lf 1187980)) (node (lf 3825639449) (lf 109963243552820) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 5369126960) (lf 16846119067) (lf 16846119067)) (node (lf 991351) (lf 1062934181703188506) (lf 991351) (lf 991351))) (node (node (lf 8043618172539877081226) (lf 1135014318951071772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557138589) (lf 9371657643955939688476) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345490653) (lf 127555362160720) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634747966) (lf 8560172059089269456956) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12148121769) (lf 1008913531397734458) (lf 12148121769) (lf 12148121769)) (node (lf 1026937276696404162) (lf 1008916278297755678) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108608659625) (lf 8781496930589865377800) (lf 128108608659625) (lf 128108608659625)) (node (lf 3260685) (lf 8191345269503022563398) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (node (lf 4362477615) (lf 963856091828633628) (lf 4362477615) (lf 4362477615)) (node (lf 7852433477) (lf 9150621013826612281444) (lf 7852433477) (lf 7852433477)) (node (lf 8657903697) (lf 1071933684510752780) (lf 8657903697) (lf 8657903697))) (node (node (lf 14295670931) (lf 117657408987222) (lf 14295670931) (lf 14295670931)) (node (lf 16711622825) (lf 1135012668878323776) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344076) (lf 140749501890608) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153058410315284664) (lf 891816085010481200) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230797) (lf 878300894658461736) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592303) (lf 9150359765465805717532) (lf 4362592303) (lf 4362592303)) (node (lf 13134604257418583777378) (lf 1153057309057876060) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 2105473) (lf 1153024867290447932) (lf 2105473) (lf 2105473))) (node (node (lf 15503532199) (lf 1135012668542779456) (lf 15503532199) (lf 15503532199)) (node (lf 128106595147973) (lf 9298167911833444024360) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255283307) (lf 1062924286098538504) (lf 8255283307) (lf 8255283307)) (node (lf 3211553) (lf 1062970465587003472) (lf 3211553) (lf 3211553)))) (node (node (node (lf 110511187370119) (lf 3457393) (lf 110511187370119) (lf 110511187370119)) (node (lf 11363716799950966136882) (lf 1116979578671136798) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 118211661586583) (lf 135799081664524) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 846761396367917082) (lf 2007219) (lf 2007219))) (node (node (lf 14429659287) (lf 878296495538143256) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 1135030261064368224) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 1153057306910392380) (lf 140202833862871) (lf 140202833862871)) (node (lf 2072701) (lf 108857020432432) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592731) (lf 878307491996762156) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325167) (lf 7084387479601361141788) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079493) (lf 6936606350433440595976) (lf 134706081079493) (lf 134706081079493)) (node (lf 8658034753) (lf 8117459212916736180292) (lf 8658034753) (lf 8658034753))) (node (node (lf 128104447402121) (lf 1026937276360065108) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794253) (lf 8264952087519248678956) (lf 1794253) (lf 1794253)) (node (lf 8389501029) (lf 6936669403027247153164) (lf 8389501029) (lf 8389501029)) (node (lf 3424565) (lf 9445732885811436437596) (lf 3424565) (lf 3424565)))) (node (node (node (lf 147337511141389) (lf 3416479) (lf 147337511141389) (lf 147337511141389)) (node (lf 1515687) (lf 1008900884195442732) (lf 1515687) (lf 1515687)) (node (lf 8120967193) (lf 846761396367941658) (lf 8120967193) (lf 8120967193)) (node (lf 8389566565) (lf 8781496940485470027802) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437673631771) (lf 774704907143184412) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311901) (lf 963880281621315608) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338141) (lf 108863664291910) (lf 6510338141) (lf 6510338141)) (node (lf 141304224719037) (lf 1071977664975962160) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6510092313) (lf 1144021519413788718) (lf 6510092313) (lf 6510092313)) (node (lf 140750441922748) (lf 9371900838335818137628) (lf 140750441922748) (lf 140750441922748)) (node (lf 9076870068535266394278) (lf 846751500763267080) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1157564758855778496) (lf 9445723865418042146884) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 7315267629) (lf 1135030264486920288) (lf 7315267629) (lf 7315267629)) (node (lf 15906611405) (lf 7084387492795500675124) (lf 15906611405) (lf 15906611405)) (node (lf 1135037413527748780) (lf 1044912086343614476) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3227973))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 59927477755949) (lf 1135032463510175844) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436465223) (lf 9298023803242437673012) (lf 5436465223) (lf 5436465223)) (node (lf 7449927727) (lf 7305757406889440149516) (lf 7449927727) (lf 7449927727))) (node (node (lf 774704907479523466) (lf 3408255) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1466519) (lf 837765197866680366) (lf 1466519) (lf 1466519)) (node (lf 6241869851) (lf 1071955127940530202) (lf 6241869851) (lf 6241869851)) (node (lf 7852433461) (lf 8560172040397571784730) (lf 7852433461) (lf 7852433461))) (node (node (lf 10404368998033204142098) (lf 878307490923020316) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 95507501207548606221221916) (lf 9150539907251877609496) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510338129) (lf 1112511167039520838) (lf 6510338129) (lf 6510338129)) (node (lf 139104664527037) (lf 1153043558988234800) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1297089473536032792) (lf 954870335466537012) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1614019) (lf 9371954881531346681884) (lf 1614019) (lf 1614019)) (node (lf 66527500755045) (lf 999873890375565320) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 8707908145663846449220) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3227993) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 1008889889079164952) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1117015866312949856) (lf 14698586323) (lf 14698586323)) (node (lf 7449944145) (lf 891789697402585100) (lf 7449944145) (lf 7449944145))) (node (node (lf 1237139) (lf 98965711314996) (lf 1237139) (lf 1237139)) (node (lf 3825541145) (lf 1135006071808557108) (lf 3825541145) (lf 3825541145)) (node (lf 53332555767837) (lf 120958292295728) (lf 53332555767837) (lf 53332555767837)) (node (lf 2089207) (lf 8707854079378573721626) (lf 2089207) (lf 2089207))) (node (node (lf 33537051025421) (lf 864777999202385950) (lf 33537051025421) (lf 33537051025421)) (node (lf 103915996946589) (lf 8412471988117571960860) (lf 103915996946589) (lf 103915996946589)) (node (lf 17181712604) (lf 135805524607056) (lf 17181712604) (lf 17181712604)) (node (lf 141304358985951) (lf 8117459208518689669180) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125355869667490) (lf 1135014320964337722) (lf 125355869667490) (lf 125355869667490)) (node (lf 12027736550504384708614) (lf 900814494748737576) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899561) (lf 8707745983091911983112) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244303) (lf 8560289158177139441734) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3424613) (lf 13356032135) (lf 13356032135)) (node (lf 11215908654132681343016) (lf 1134992877669023772) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134705007206597) (lf 135798813229064) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577380159482921549872) (lf 8781641047976964751372) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 98966516727954) (lf 125357412974692) (lf 98966516727954) (lf 98966516727954)) (node (lf 8254873627) (lf 125357748519012) (lf 8254873627) (lf 8254873627)) (node (lf 9298167940976408625308) (lf 891816092325429308) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389615675) (lf 1062952873400696880) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730829) (lf 963877533915988008) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228243487) (lf 900815593455075356) (lf 4228243487) (lf 4228243487)) (node (lf 128108474425541) (lf 1071984262045827123) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023808609) (lf 9445723861019995635772) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15503515783) (lf 117661167542358) (lf 15503515783) (lf 15503515783)) (node (lf 110514207752328) (lf 9298275998224501112872) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040960235) (lf 8781641045777941495816) (lf 16040960235) (lf 16040960235)) (node (lf 3408169) (lf 1071978764487606352) (lf 3408169) (lf 3408169)))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515701) (lf 864783497096069160) (lf 1515701) (lf 1515701)) (node (lf 1108007568553853078) (lf 98415686582284) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056419) (lf 999883785980215322) (lf 2056419) (lf 2056419))) (node (node (lf 14429642887) (lf 954870333587488792) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504365) (lf 1144052853481914492) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699579551) (lf 1112511166905303108) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658288700) (lf 1071965570347876400) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122058542669974) (lf 1035935128222482476) (lf 122058542669974) (lf 122058542669974)) (node (lf 4362575921) (lf 9150422815860589019164) (lf 4362575921) (lf 4362575921)) (node (lf 1892455) (lf 8559919828922833928200) (lf 1892455) (lf 1892455)) (node (lf 141304359002305) (lf 9445624786226239815748) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1044936279962468488) (lf 1008923977362178134) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1925327) (lf 9297996777246626889772) (lf 1925327) (lf 1925327)) (node (lf 139104127639781) (lf 8191048000041778364428) (lf 139104127639781) (lf 139104127639781)) (node (lf 3522871) (lf 8707908159957497610334) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 15906349229) (lf 1144040762276560998) (lf 15906349229) (lf 15906349229)) (node (lf 6375989319) (lf 9298023806540972556346) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452495) (lf 8560136003903971360780) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 148437157003270) (lf 83572548526104) (lf 148437157003270) (lf 148437157003270)) (node (lf 1368215) (lf 963865987433283630) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 135802302988336) (lf 14832853203) (lf 14832853203)) (node (lf 16712114357) (lf 891797393983979546) (lf 16712114357) (lf 16712114357))) (node (node (lf 87421711769747) (lf 954870333855924252) (lf 87421711769747) (lf 87421711769747)) (node (lf 139101174472891) (lf 6420178592157042720796) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313297) (lf 1112519963132674118) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345131196) (lf 1071986461069115440) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15235080355) (lf 1116999922052169780) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 9150620974244193681436) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 1152996279987863560) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211529) (lf 9445795923012080205892) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3244381) (lf 4630585349) (lf 4630585349)) (node (lf 15973466287) (lf 774704907478728732) (lf 15973466287) (lf 15973466287)) (node (lf 14698569875) (lf 1117019164847833190) (lf 14698569875) (lf 14698569875)) (node (lf 7449747505) (lf 8707754992490189996044) (lf 7449747505) (lf 7449747505))) (node (node (lf 14161207443) (lf 105562781081664) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 1135009370343440442) (lf 12416622761) (lf 12416622761)) (node (lf 12839366271999406669852) (lf 127555362160688) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658034793) (lf 8707908122574102265882) (lf 8658034793) (lf 8658034793))) (node (node (lf 6241361933) (lf 1008913529518686238) (lf 6241361933) (lf 6241361933)) (node (lf 7084401006900703232156) (lf 6641602571436743295004) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772475619) (lf 140754065293392) (lf 15772475619) (lf 15772475619)) (node (lf 141304358756543) (lf 8781541995173441486908) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1368103) (lf 963877535526600768) (lf 1368103) (lf 1368103)) (node (lf 127007083520135) (lf 1117002670025932840) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117020816129425576) (lf 8560181037701221892104) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3358995) (lf 8707908146763358076998) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1188972292462395396) (lf 3408231) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 417811) (lf 783713206245113886) (lf 417811) (lf 417811)) (node (lf 1098999269653364932) (lf 1112510063367127048) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 958563) (lf 9445732841830971326476) (lf 958563) (lf 958563))) (node (node (lf 116560313417880) (lf 138548129915004) (lf 116560313417880) (lf 116560313417880)) (node (lf 138001394393243) (lf 139651399680126) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701855) (lf 1112510066856788028) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599003) (lf 107757508788272) (lf 16980599003) (lf 16980599003))) (node (node (lf 6375596059) (lf 1116999921246863400) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 9150368772665060474908) (lf 12953575599) (lf 12953575599)) (node (lf 15369789637) (lf 1071986461069115443) (lf 15369789637) (lf 15369789637)) (node (lf 70927023611969) (lf 9445732868219250393148) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10920940896786848227366) (lf 136352864755832) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 127556839309448) (lf 7084333445201925619756) (lf 127556839309448) (lf 127556839309448)) (node (lf 16846282987) (lf 9445732839631948070920) (lf 16846282987) (lf 16846282987)) (node (lf 3162411) (lf 1153049056546455632) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900812294652502150) (lf 3449251) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 2007221) (lf 1116985076229275688) (lf 2007221) (lf 2007221)) (node (lf 5839167513) (lf 1062947927746248716) (lf 5839167513) (lf 5839167513)) (node (lf 1728691) (lf 1153006175592513562) (lf 1728691) (lf 1728691))) (node (node (lf 3825410057) (lf 1035935126880305176) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860077) (lf 7084360455804573614104) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161129118) (lf 1062957276212330564) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768221) (lf 127550328799280) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6509813789) (lf 1144021519279570988) (lf 6509813789) (lf 6509813789)) (node (lf 8657575985) (lf 1008916278163537948) (lf 8657575985) (lf 8657575985)) (node (lf 131407277777123) (lf 693629112627183624) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224751841) (lf 1062957271447371844) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1342130966160048162) (lf 1135024766928781398) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925339) (lf 1008916279237279788) (lf 1925339) (lf 1925339)) (node (lf 130307497500845) (lf 9445426597056309575692) (lf 130307497500845) (lf 130307497500845)) (node (lf 3375425) (lf 9445795942803289505896) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 1144050657881211000) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 9150593972437638709312) (lf 778319) (lf 778319)) (node (lf 1076488969238724782) (lf 7305793435686459179020) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9731932296) (lf 86871083409438) (lf 9731932296) (lf 9731932296)) (node (lf 1515577) (lf 1116988374764159022) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 108863664209968) (lf 16846151899) (lf 16846151899)) (node (lf 16443547861) (lf 990876586591518746) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043492070650799079562) (lf 1116978478823964700) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100906021037) (lf 7895918118056491204636) (lf 139100906021037) (lf 139100906021037)) (node (lf 794705) (lf 135804450734160) (lf 794705) (lf 794705)) (node (lf 9445872510601273245884) (lf 882808886426894396) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12148121763) (lf 878307492936286266) (lf 12148121763) (lf 12148121763)) (node (lf 125908377215173) (lf 900818892124225566) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032745) (lf 8117414143935113560072) (lf 8121032745) (lf 8121032745)) (node (lf 3178765) (lf 1062958370958999622) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3162463) (lf 4764803079) (lf 4764803079)) (node (lf 3288719405) (lf 864776900026302492) (lf 3288719405) (lf 3288719405)) (node (lf 5704933445) (lf 9150593984532266614870) (lf 5704933445) (lf 5704933445)) (node (lf 8657936465) (lf 999876089399083020) (lf 8657936465) (lf 8657936465))) (node (node (lf 14295441555) (lf 13423370384) (lf 14295441555) (lf 14295441555)) (node (lf 12953526425) (lf 1008911879311720512) (lf 12953526425) (lf 12953526425)) (node (lf 123709890928797) (lf 130849266098224) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303956185273) (lf 9445795899922336022554) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12684861595) (lf 1144001176099864606) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808193998979228) (lf 7822194192156302082076) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162520133) (lf 1071977664975962163) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445881521099734106302) (lf 1044938474622943292) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11342766243) (lf 1035935129564659776) (lf 11342766243) (lf 11342766243)) (node (lf 8486430125394151096454) (lf 8265105207707556298792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020815994978472) (lf 990866690986868744) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3293467) (lf 9445795924111591833670) (lf 3293467) (lf 3293467)))) (node (node (node (lf 92918464454791) (lf 3375473) (lf 92918464454791) (lf 92918464454791)) (node (lf 1466515) (lf 109961767157790) (lf 1466515) (lf 1466515)) (node (lf 5839052823) (lf 806229005090111500) (lf 5839052823) (lf 5839052823)) (node (lf 2056437) (lf 8781713105571002810380) (lf 2056437) (lf 2056437))) (node (node (lf 10268893331) (lf 878287699444989976) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 1026943870007279712) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664121374) (lf 1112518862949941308) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16846250171) (lf 1062957271447273520) (lf 16846250171) (lf 16846250171))) (node (node (lf 6375858207) (lf 878300894926897196) (lf 6375858207) (lf 6375858207)) (node (lf 12819325087) (lf 900818891990007836) (lf 12819325087) (lf 12819325087)) (node (lf 134705812644037) (lf 1153057310265835630) (lf 134705812644037) (lf 134705812644037)) (node (lf 8658067521) (lf 9445795918614033694780) (lf 8658067521) (lf 8658067521))) (node (node (lf 10920940896786848227336) (lf 139651400097918) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1486246157188972610) (lf 6862999537914772619308) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8389501035) (lf 9445795890026731372552) (lf 8389501035) (lf 8389501035)) (node (lf 3178801) (lf 8560289170271767347292) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123072213014) (lf 864785696119324716) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120967253) (lf 1153057303689166860) (lf 8120967253) (lf 8120967253)) (node (lf 8121131109) (lf 8191201130125690634266) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393353) (lf 1144021517937393688) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311925) (lf 7084387477402337886232) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338141) (lf 1112519962998456388) (lf 6510338141) (lf 6510338141)) (node (lf 139105067049149) (lf 999920069864292400) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 4362313753) (lf 1035935128356700206) (lf 4362313753) (lf 4362313753)) (node (lf 106115624304824) (lf 8265096193911231774748) (lf 106115624304824) (lf 106115624304824)) (node (lf 131407143526599) (lf 8117261021547782684680) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157564759124410592) (lf 8560280149878373056580) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1417261) (lf 1117015862219309152) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 9150593961442522431532) (lf 14832738501) (lf 14832738501)) (node (lf 1067481769849749676) (lf 76971183046668) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 783709907710230552) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 9372062987713613070400) (lf 16040845519) (lf 16040845519)) (node (lf 7449976937) (lf 8560172032700990390284) (lf 7449976937) (lf 7449976937))) (node (node (lf 1187976) (lf 94567664803884) (lf 1187976) (lf 1187976)) (node (lf 8120639541) (lf 954862086713409588) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 12013142064) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1040503) (lf 1071941381092147226) (lf 1040503) (lf 1040503))) (node (node (lf 1286173) (lf 1144021518205829148) (lf 1286173) (lf 1286173)) (node (lf 139101174472885) (lf 6346436651858344083484) (lf 139101174472885) (lf 139101174472885)) (node (lf 140752589668572) (lf 135805256138832) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138711704186634616894) (lf 8707746011679214305340) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15369347241) (lf 1026927929907249210) (lf 15369347241) (lf 15369347241)) (node (lf 1026937276964839618) (lf 9150593953745941037086) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136904835915977) (lf 9445579717244617195528) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293453) (lf 8560280150977884684358) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 35737416605737) (lf 1008892088102420508) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327672045637) (lf 9372081032898448162936) (lf 64327672045637) (lf 64327672045637)) (node (lf 8657903665) (lf 1152998479011381260) (lf 8657903665) (lf 8657903665))) (node (node (lf 12147990681) (lf 117660831580246) (lf 12147990681) (lf 12147990681)) (node (lf 16711622809) (lf 1144019868133081152) (lf 16711622809) (lf 16711622809)) (node (lf 8265136760400524181660) (lf 140746079264816) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1121531563521933496) (lf 103359462211632) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121508719730843) (lf 878304193193394216) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592287) (lf 9297933718055750565916) (lf 4362592287) (lf 4362592287)) (node (lf 13134568226422340206660) (lf 1044957171353976926) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 70927023841401) (lf 8191345264005464424508) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11745419427) (lf 1135014321366990912) (lf 11745419427) (lf 11745419427)) (node (lf 110514274869385) (lf 9371954888128416448552) (lf 110514274869385) (lf 110514274869385)) (node (lf 893035) (lf 1071931485487497224) (lf 893035) (lf 893035)) (node (lf 3244321) (lf 1071977664975962192) (lf 3244321) (lf 3244321)))) (node (node (node (lf 110512261111943) (lf 3482023) (lf 110512261111943) (lf 110512261111943)) (node (lf 1387172460663054386) (lf 1134993977180651550) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 122609976533143) (lf 846775145632071692) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056439) (lf 882790193923751962) (lf 2056439) (lf 2056439))) (node (node (lf 10671546515) (lf 878300893584719896) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026805) (lf 1144037460319125600) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025162911) (lf 1112497972765573188) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727329366077) (lf 990900775847247920) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 104464276209814) (lf 109964250415148) (lf 104464276209814) (lf 104464276209814)) (node (lf 17114325151) (lf 900822190524940316) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 7305541231908302716936) (lf 16443613413) (lf 16443613413)) (node (lf 70926620958785) (lf 8191246189211708604484) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 12416524425) (lf 1035944475614822484) (lf 12416524425) (lf 12416524425)) (node (lf 1925325) (lf 9297969755648862617644) (lf 1925325) (lf 1925325)) (node (lf 7315693613) (lf 7231817308207136849932) (lf 7315693613) (lf 7315693613)) (node (lf 3473717) (lf 8707908158857985982556) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1206988891270258692) (lf 3441021) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1515671) (lf 1026915282704957484) (lf 1515671) (lf 1515671)) (node (lf 1549291054145634328) (lf 846775146571595802) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389566549) (lf 9445579727140221845530) (lf 8389566549) (lf 8389566549))) (node (node (lf 50029859676187) (lf 878296495806578716) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538661785629) (lf 1008916277895102488) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338129) (lf 135802974240838) (lf 6510338129) (lf 6510338129)) (node (lf 141304224653533) (lf 1153042459476590640) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1297071879068287000) (lf 837768496066019380) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 140750441922744) (lf 8265105201110486532124) (lf 140750441922744) (lf 140750441922744)) (node (lf 9076843046387410583718) (lf 882780298319101960) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1157563659344150720) (lf 8560289157077627813956) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 4094009357) (lf 1144037459983581280) (lf 4094009357) (lf 4094009357)) (node (lf 14832738445) (lf 8264979113515059462196) (lf 14832738445) (lf 14832738445)) (node (lf 1957999) (lf 1062926485121531916) (lf 1957999) (lf 1957999)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p40027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30486050c580ea058486248bd80e6027403a817321760d440af80e508e622f286ac073013a0b2436e83f107c2224c866c4c3219d43061648073013a230436e83f107c212f445c84a50a2e3baa84fc2c900e6027446088af0eb22c1c84f817d02f6223c8668892859301cc86090d307e20b2486a837f06a60a3416386dd07c201cc86d811f219e1314225809d0d7a232c39f88d2a1b70b241be852700e6051486cc09d1125435616482c705720adc86a90c300e60274465888f0e7e234c26e90d788ea22f286ad0d521750b2686080730592434a867c07500e6433c6ed87e9825e3992164c7750eda1cf486a807500e6027485d88d311960554861869f06961b1433a851d0e3e220c443888510fa21e43f490d70292419444988ab05e2092c07e82c8a1af0b7437386e50bc2227c190830b112622ac092824b05914356860807500e6058426f90d5013a22f445783510eea057c46580d908ea223a86ad0c100e642c4869c09d115d434603a90c784fe09ec0af50b180ea42c2860c07321820b1c3a190c713fe027446950c7a18e42ea860c73d218e430403a8073013a42ec4ff81610992234c34f86c521a20d0438f888f110605dc151888511261fbc0a482dd06e1434646986c50d3e01d40b084c900e603640af833906ae22ac866871f04960b94449888710fa1fa416490cf824204946fc50cd80ea03640af833902c2132446990bf0d3e1b1438f87ef2197221444150c7a1820d8403a807302960cfc863873d013a27ec841814905ba02fc06088a711720a6434390c984ba417c1b850c78a4e4306860851d0eae0b1a860d0c1218b430c85dc0732175430e03a8155029a399a860c07500e627fc0b0851d013a0b1c3a188d2a17b12240ac8106a1530a2c1bf42c780e602741f983e9217a225c16390a91146089478989ff0c3142fe03a80d9017e057c453835706a222ac7fb88ae8ff721dc3fd50a9a17a225c03a90a8a17b01d40a68e6ea177027444b42c780ea429416388af21630d441bf827f02bd0b1e85290b1112601d40b084c9197e39bc1f883e9160e234c274834101ca057c1ab835b1156228c16382c5044a07a438d8ecb113e220c1938885114e1fbc7fb50b9a0261e5a85bc383215b00c48568078976f16ac5db50b581ca42ce2128464a16301d473780730242380a857c38300f642b61c990ab8f421fb440150a986b608a4147815ea14f202443387a6a14b01cc04e50a3882600f403e90a1a02e02423fac7f50fee2202583c0750046008400b83e9213e0584273835f02be2c1c460817d111d427e44b8175118127ee44b8171111d1f7643787dc91e727ec0be88f2a13b0d6c114509b8972420e4499083112d42661899050a12f1a540664235846a228a84ac8af11961d244695093837a15fa848c34f2109423e2a28670a0bb1a9415e905ca11b1a942d386baa117190c31c862d1fa14226352905ca10f0d441bf5085837208a283cc6690e2128561ae861693ef27dc3ae875b13611f863f08a14a03f030c25f49c1839e09dc80f87c48fc341e44e047898f121f8212ec24904b9420e0b688aea0b712e403a807320b542064428868a0ff1d443ae89bc8f97217c3e549ff80ea138c0b049c193821d7c4ff507d8fe621b6437886ca0f71a4438850798e8e1d244d8506580ea094c83250778f96217c43850758bda06a20b2c7db10d505860b0828b02c941ce0c090718f3241be43b87bca0db1a54388506b8f121fd2834c35306fd419e2958564a0cb0d3416950638d4a1a3c15986baa0c314ac2bf505f8fe21f6e43e87da8fc71b5439c478b8f161f8c13b47c990de1f22426c8851099417634486ba90bb217c42e505b864a052282cc66b0529415e3658670a0ab0c7406549f793721d844fb505384a61a9c36a86708e6f213444287c4845f1b2c39b422d845a0a2411747178926045a389c7170cae1c4a828c2530da20b62827c6ab01ba1094231504d8d4a1a2c585504b84a60b4a823c6a5208d4126349871497631a945d843818d520704298857c86fb0e0413d837ca08f0af434686bea08b1a5c2b250438eda0d4c39c50418576079a81fc0c1011301cc044503d80e60844200808a8ffb219c3fe503b856a079c81cc28906f140de1ff814301111b0615c86c0876f0e241db50358d4a2eda5dcc07307f6022a5dbc2bd0d81285650a89f70e9e26e25dac6570cd2113a586c2bb01ba03e2585c2bd0d7d2c1e06c80d709d60fc40154b05960a2c1c585846b16192ece15f86c097630afc35f4b0996122ee45dd846b17692c265848bb708da2eca584c47108ee2ec2582cb03161211b45824b0388e211dc58150338d161ae23e7c8750f9d40c61c18539005e0e523c2c07b0f361e143fe839486f70ab41bd502f8f3a1f4e42a88308f0f1e1c3e9502d892a19c23e8c8770fa140ae10f8092a053024c808d0110fa1409e24c83f4a04b00dc02750238b82086c0f750218d121af2402c8751009407e44287e2a03b1f3c43a8796a03700f4049501983c601b280bc797202b21d43d1501390ea1ec2808c8770f49403e059802aa01b107c30d500b8d5206f414a5009832a00aa803c3fb0735401615b80f8a0071a9c3089001838a16025e2c5850b262f127ffc1bd0af93ff62c285290a793fee06e84629ff301141dd4ff785320b7c1b84ff58a5215b27f9c1910055) (ReplayFast.packedGroup 6 0x80c03e47378e6e073a84fc387213d1e563f68794a33f1b348cec6910e1d466e37084b0a33300dc82a519781e214340c35195806e45828c9c1e1052946463488714a31f0ddc156918d856e031a8c5c48f0ce14626007810a8f0b00c43c25115a22a103c2088fc6a30f18ec7d45185829228ba416c82d10ee1ef40c1518383ca0a528a2c12d228946063c387b68fcf09dc3fb87e6a2830b1455647b390ee1eca3e0d1410f8145fe09881231d2d45f601280caa2f70ad41bb51798f8245040265177830e41be837882ca2eb16dc2da852b0b0139d60f181ac9bbb39d46ee81251c1539d6090812f1ce945ce3c7917190ee1e628b7c36f156d45b61c583f4a2d70e1c1cd50e9805a4092751d16300f12f2603a90e8906320c442a87fe978f2f1c720812b1bcd2f1e09381331d452ef636987388e8f2f1c5de8747179145a610a8be8a2bb0d448ae8166a2330d9c88c42d784a60d5c16b5167806e459601691638f3221dc3c7916181e201324aac12d024604c46f242399272257411c895488cb1aac32d8464a2bf094c16b515d84fe0dda583c35b160d456e3389121071a0fd2428c86f10a1456613381a4a2af10943385025839a4092430c8610ca545568738b6ca297452c0855153826a02a40665151858a3a828a7c01b034d453600d81a4a297003c0f95149800a07ca8a3c44b088644828a2c1231bc5450e1c383c3213d450642a8792a27f00c429c8784a27b1434257513b8a0603c40c04053a1f22072028c0530002014289cc133226f10e485b513585160dda81bc073206d44ce2238441224144c61c3839ea25f0364802512d8f3a43ec0c350b58d5642d2895caef05d62bda894c1b904550b5612982d48f631ec443a87baa23f123488f5127857e0a523e1c7ed0f85449689083f4a1671aac8595123a0961b6a890c5cf0b9a19c288fc143098544761b38182a2370ab41bb5119842a29da88bc267052944567d58f99082a3e4a7d5c40b08123eaa889c07507e9444607580c8a21f1cd4277510d8e561862885c6d105a944261c68670a20f0adc1bb510588920322881c0f70529357e0e68d5ea203140c0c150ff840e081471747a18fda1e8287ec12700f943ee42a87c0a1f321dc41650f78d561192879c48d0e5643ca87ac48d21e7147427750f1826212c2877c38707f6156c1cd50ed80ea02a438b50eb825a01f2874c0a90932045a873cbed01022af2872c02d00f5438e35586a709e543861ee83d921bf1aac35384e8a1bb0f7c1ec90d78ae6185a86ac1df00dd1ad635a8670a0ab00b402747b5a0aa032237ec8550f691bc637886fd0ce1434e02183bf076d43461ef83d90ae6184a867c3db07c2433612b8255005543162b983bd076d430e3958776a17f209441a842107a212ba280c5011fbb42fc27f85091fb942fe2808fc109ee3f22280c5010a2a142c7dc50bb8712402c14a83b7077206dc1f4841b005610b423150b183ca03dc037509f87ee11241cc509b83663fd2278c3fb011913b627883e509d9420e1f383ef09d5420607084628fc71a9c1ac87e28e731a9c39c507f862e416e368870e85a7094c18882d3032e4086054802a976f0af40f34a118d8a1a7c3a086090e3922f612988bc937341fc4dc8757142127fe04887a3809a1e8c43a878c93f701d40b049d3806a26f603d879910ee1e3c026481990320f5a4acc383006210841c989378ff62072498c031124f01ec21089058f421fb441248f38566031a45ec35705a522e61a983788d7b1a9435e488f8d4a2eda446c79b009e1e4643387908fc31f8448282ef11f91f86178830512b10b2611481c50c2505be16490a5119e05bc3f08325111a0df20b7c16f214a1f8445e888f111b22e43f08767111a431245ec8b905920fc41f090cd123522e685282c9119e05bc85287e10ee6223e858889682df42943f082c9003e430c45c888f02de433c46788c10a3a12d41be831f019922e686190a50fc20b2445c888d119e0c943b3837c917342943f082c920b6233a447d0a5112522361f883e909de427c27447e18592249c3f089d311e5220e840888290a721dc42947e1917a22e486889270fc201cc04e807507e205841f484e901ca057c1ab83390992230445788d3115605ec0be869f0d92224c447871f111a41ac85f47e18e7a24b43f0492780e6027416488cf124e22e403a816109be434445e8931058e1dbc49ac8cb21ae223a498c73d212a24b63529020924f22f446988b900ea03640af835711561b2434f82c9119e0ce414681610992249c163871f0a3a220c867888511261fbc85f49278e7a436c84a48b9917a0b2445c8927125a426c4de492d858e0b241f883e9125a430c2798931214a234a498c749214a1aac4fd88cb21b6233a496c937126a1d2449886a521b627fa493c8b9058e22f41f883e909de430c49689270e9e24da45cc8bd07e20fa445c84ef218922e603990d313fe1cf4164807500e6027486290bb2106233c28e833f02920c643b780c1017e0b7445588cb1172229c15286791fee417e82f825c93ff01cc04e89fa91e723cc4de48bd859201cc45e89ff013a233c3b2909a93a7233c86a89d2917b01cc04e88bca13701cc04e909b0a4d436e15f9020a1ab01cc860c063012d427e03a8351160f03940af48bd960e22ba164c2c900e60274460909f218222f444750c1a1aa)) (q (ReplayFast.packedGroup 6 0x104c8efd25d0122052c0a691dea5674acc03c52b5823e00f4209820300fa4ace3cb901501220534958c1391ce53fd620e8ff4a55f1004108808ca55b171c8d952ab8dfe24b2941c68f25054aa694c901aa54f10e485652a5882e056404a52a380ea02a4063819300554a86063869b01914a7e36882d6a53b01ec94dd0ab07294a663d2917100f54a5e2e585c90ce149be018821924de406a94ac3a5042e159c30b5293901220ba948c455074549ce2e3855524e54a3e2a991d6a51b0e1c1fc83f4a51717043f2528987260134888c43322214a1e1fc855322d5494e1fc9252a50b171c86b525d891a124c79a8e73082e4972941c2b30d794a060558430a4ff00940d3527d883247128b9d173233149ee10c9271203549e687488850f1949de2098569044a49d61d290a7203549ce2a49264a4e300b4937c7a524db45c4935c1fb00f549a61fc854b0aba0e5c8c584c50bce0fd2933c49b0ce149961fe85f322db1c14379918b22da19c2931c355109149868b990e8a4bf07ec8725173a2e6439292ec1590121496e2b091d6a4b31be4338525787fa1bfc2f949c18f3e1e5c3c39015138149561fc83bf24a715848b5525190fa493e3d2917100f949363cb807e874f11bc1d3473b8ac244c21acc3590daa1cea847c551211d492e295857ca4931d8c38851c78832471a923c3d907ce17da922c42508c5490e06281aca407106490152418b8e17da91fd1e7105548f6243810aa42f121490b523b8f4201e291cc393246f20143fc52318aaa17da917c1f7246248ba91ac6930e2148ce1fc85610bed48c61fc8cc91996172c2e4839f0ac219c42209130a45f0fe42b085fb097644c2916c72b21a148ae1df804300d548a639584e8a44f189479d522581be038c0155223a02a0242910c6fd0f52024290fc0351b29487636e85e4a437006403552198ae60eca90bc4f7095d409e20f9026a42b120c24283f5083e3cd2909d04f0769484610c80130f4a024a009c7d10b7e086400987e4a36f46dc1ca520f8f1a20141d15029843240a489f520da40e07ba905c04100d148261168a30a40f1f5440c520587f60222901c0352055480689b8f168a9306342a451ff8e6a0a528fec3bd073947ee01891f988720e4a8fbc18b005547d62438108a3e7111433851f187aa12c28f7c54f0ac619c28f6c72b0ef546be8d78f16a3d7010c1df806ca3cf404c24391e7020d47a613b8888a3cf00443c151e58ad20e928f1c0350099478616181f2a3bf39cc8eec0a9022d476e6ca91d9805a01e28ebc3f7089244c28eac4551f55474e1de909ea3a346ec75f50d7883a435a009c01303dd473e01a8090a39b082487251cb883a0ed22a4c5490ade14ca8e4d0ed1ce5471e01a91c5844a024a8e1c0350125470680a91baa37f02a406451bd80f6000404951bb8432025289fc5bf222b08640f8510f89de442e36a835905a943ce10f901aa18b056485e909b801202427fbc025018d3fd62b983b69f5700f41d14b0384322706049800b03dd221680a887d8432406a43dc451074521de01a88758432024a437c02d1381219e06c80f890cb0e0c89f4863883e443a430c6a12135217e23e8b028d631a847fa456b8d4215aa2b6c6a10ad90e4e1c1839287230e0c1c8439587060e5234ec69d0d611c7e34f871e8e431a7c390471b8d3e1c6a391c69f0e451c7634f871c874f0e141d343a5870a0e92130c24904c1096e124825a84bf092412f43a3870a0e8a42ac33b1fed2126129910a908f44542038faa908b107486247f7883e43ca3e6c7f70f992046437881084ef21bc13b47ed90de211a3eac7ed0fa91ee63f687b88f5b1fb43d647e590ee1f9200ac877002920fe42f8848906f21f4430482990fa21ea413c87d1089029644280a48fd720fc3f5481790aa20a240ac867104d202643388088f0721d43c1478190ea1e02409c875106d194e43286529023218c32943d7902a0f5a407c81307ad1f9640883d68f5f205c1eb4783901e0f5a13bc7e504ed02963d780a4802b1e0c00a47818f02005280dc4132035436e35290da89e301cc2784a1186922842849c6a9212542062169080845f1a9c117508d857a4232830c6a920c1410e35390428e2f01d438b4bb38d4a2eca819c6a520651b0635286c096171a94585411980ea046208ac0750229046e03a811a823b01d408e43bb87120eea1d9c38907653fe61c48ff885b7094c16d42d984a60b6239dc6a70e75045e03a811688630e2c218408d80e60232043c073010d1afe35286be8d771a9435d46b98d4a1ae21ccc387073115fe354857ea0031aa480045818d5216022bdc6a90af53ffe3548ffe8afb1aa42be43b987120ee21dac389076914ce1c68532873b0e1c1ce408b80e6022a7fdc6ab1ff51186355846088d31aac23444638d56118a233c6ab08cd0e7e1c3839ea09b169c8265007870e401a41ec855107946e613380c6a36f1fec3c751b5809a1e663cc878e873f0fdc2238563073d46ce20e83f4a31712448c551b18f321e928d7c3c31e6d46b622a83d70746204443b8806a3570f641f284bea353151c2ab8670a34f0fdc1cdc387079a0e6a3ccc8770f31034e01e83850f1e1e94403804d009e024404983a301a60d1c0d889c08f331e648d24041807e01028d2c20300f5010602082949383415402682a71381468e43b87992343) (q (ReplayFast.packedGroup 6 0x494c2b0925524ba0f0c8988f251e6e10cc22684450826406c2869277252e4b4c3d28f3b1ce643e403a9215095d45968ed901d1c121e64799812f00f21e743e99165235e3c9490080430a1a332466583f922d60e642ae8433242e12bc79a8483090e106c73983b500ea116494b928ca35f4594799812f23624a9c79b92871e2d4596799812f235e3c948b29200a35f3ccc09791b1254e46ba889d10b09e5407670487991e6604bc6648ccb1e72444c7928389258214348ed8043236a00140008003216203ac96f8f3525c639cc03a80a9203a1264015811d02ba4b6a971c487029a041c3d88180a36b444c79291db00861e64799850d1c1204bc79c92c1071201e43ce90fb25c601d4054802b236a052c0c080eb216146d6799850d025e4b048da85211e6a05545ce51b5831212648da52e38f3a1f4c87d879720261e64799850d1c1204bc7398149090e053408384af0302028c88851db8f323ccc704812f1b2a476c93ec02d22c700d48b151a38f224582889cf391c121e64799812f1992332c209803d24fa4a9c78b911300064b4c73991a307ba127424d91ef22d5468e70487991e6604bc8898005082600f400192d31ce64074054811d0296468c04852d3890e05349108106a22738243cc8f33025e4a9c78b911324fa00f420992cd00f246c47398797202a024490e814b1e6a126496991dca54f0e1495352d3a5a63cda970c0f700814b4e2ad81e3073a030406290b1259f006c0d452bda242409a93ec3851c121e64799812f24fa4a9c78b527d9e6604bc88983c31e6e46c4002927d2347468c3d2527d807a104c048921d0296053479a8e73093202a48dac11d203b0b0c2df820303e6407403e51b1807a104c799812f259a01e47398797202a2014048921d07460e940a58f3508a215a424c8f3b083e459e27984eb0e56149a889cd9522ce476a3ccce091992332c88991b11e4a0e248da811f024239cc03a84930152046c38b83570f3200cc01a927d1b291e663cc83fd236a047c70481211ce6124c889909f1e2e00c48d88f25071201d496792bd22c236540218e09236a444c84f8f1700621e641fe811f024239cc24980a90e2e046c1ab91b11e4a0e2403a92cf257a45846ca8cc9199649f696d802aa36b1e641fe91b11e4a0e2470491b51e2e00c403c8797202a404c93e92e10012497496952e1a4ba023a956c38925594b7e0aa8503243a4b760c092b1a1f61ea2932d01524391e668d88f250712444c7048cc919963ce49328799006600d46ca92b1023e04847398075092602a48ee811b00560d5c96dd0b1031603dc96a52b18f3200cc0188079257e1e5c79b90151fea3cec20c92d924fb053495891c8a37f04e48df50b1813a01aa3ccc03124fa047c3cc81211ce6124c8ee80a902360d5c03a83891992332c95c8f3722c2365402181e3216200ac037818b25ab03d414a527da57e3cdc01880790f361e443cb901522c236540218ff524fa3cea95dc0470529487620b921ca4cb444c84f8f16a43b055404851b19c1246c48da8f17243a104c01e926500624b34739849307fa0e4c21984c50de64774054811b256f0d5c16a5265a5761fe2917c07507fa171c20f9027071a49928d8d1131c123ce484f8f17006246c491792b6a59b00f4209814d02424b2e048901700f148be70491b51e2e4876209803d023e48728dad09f222738248da8f3907fa444c1c492cb259a3c5c018922f00124b540908e7300ea124c05491c9259e477408d835710920b5426285cb08660fd41c9841d0ff23cec80a92d9844a025296bc3fd0e0a112c26252d580620ff403c8797202a404c92e91c925a702541e88419082e041c79d8f351ce64b462e3902780ea409a8e4c14b029a4722917d2cd1e2e00c49658389236a3ce41fe922f00f204847398075092602a48ee811b02960d5c96780910f4a1fec1c9843310921312967c40508320fd42e38f3aa45f1e5c80a922ea59b4b2c8b281211ce6124c05492c723b94b2e8da8f39023e459478b803100f21e5c80a9013023e48bc00481391ce6053408383d123a1497610c8ebea45f0e241fe925d24fa3cec2e3841d07ea3afc03a82191ce6053404751139c1246d479c83fd1e4a104c01e9113245e3c5c01891df0f4a45c43fd8079072604842198e730926477405492c9898a046c959c357109148be8898f251c1246d479c803d08260ff46648ccb0892475c8ef854b0aba1e9c8c58809098a0e8c3798451250219c2889cf25007a104c704811f22263c5c90ec0312565444e70491b51e723c941c391130f2e047c917807ca22700f420983fd202a406c048925d044a05340aa8f3b1ce63cd42e3841f222546d690e8f252582047c0908e730926477405492c71e2e46d401a8d9507824ae479b51b5a43a3c94960811f024239cc24991dd01524b1c78b803125723cdc1e08d9501e246d2963c3bf08924b1606480cd01b24b0e15880f8a583459478b8031257e01e479b879b07821e446ca921f81e2478a8b2c3bf243e459295fc0310a724ad694d8078a2cb0efc6ca916523b54876209803d256a487479b92bd23be1e948b892bf1e2e00c48d252bf87864afc0168d94a57f0f0c8ca8d94a57b1e3495dd01523bd4ae61018864a43b4ad420983850b7e080c4328f1707ee4adc3d288530fca120c22491d7098a14d490e52b7807a) (ReplayFast.packedGroup 6 0x52c1ed8073006a3c5c3fc8801202a06248e7808f0056106410b804521ba3cea78bc79926620ffc79983fb1e2e3cd601791f8900300d43cc933108023ce42df83d3023e0ffc79983dd024a39cc8ee80a902360d5c16188010ff21e1c80a81f5243a085c1128f351e76056c86e44a389463c92999c1fd082640a2251c7992662100479c85bf006e0f4c08f83ff1e660f740928e7323ba052c05483fb1e2e00bc2099333239e128c3d287fb07254cd62e38618a6670e0c3f287830f1e1fe48bc533180960f4c08f8799265f027c044532d8f5a206298cc1df03b23fcc988c0a705294c3e1de90eea5e30b5436b83f4a5db10e498852df8dba17ea944c6af182d4976017843925e620c41c952278f2a013a8e8c44d088a451e94b85f6a22344443de8180a2231ecc3e8930f020d332624b84950a95157624b83f487a71e642ae83ff07f63ccc78b83d30f4a43e46648f35199712149794cc9a3a244443cc855d07ba0f6c0398cc91996451c73980a923ba046c1ab815b24ba03dc913525d8f3201cc6648ccb018e099c913c04123ee0a528e8c3d30f4a43e43cc855d07f63c5c1ff8f33026a39cc41dc48725e50f4e3cc855d07fe3ccc1fd8f17222220ec8a38e73026a0f74054811b0586472479283db00e6010c015818924ba02541e883d325e620cc3c381f4a39300f48e451478f3215741ff8f33090e20ec1fd91471e2d47262098090a347202440751118f3215741fd8f171b2a00bc01a91a3222145e60179288a1bb1e641fd8f17005e100479c83df07b2332466590dd1e6e40c44018795009a03ac063826705aa0a5436a85790c3944466ca883b239e104c79284191e7600d404782170aba444486e8f36a22320ec8e783d10f3215741fd8f1708023ce41ff8f3320621ffc3e992f2907705348e48e728abb1e642ae8f17107639cc09a80a922f23ccc8e4922723a21e943d490f921f64b7c79a84fd242e44440c052df907639cc91391d10f4a43e43cc81351d7e0234054849902360b0c96f83d525e54b7e3e881f72229489e0548799026a106420984171e763c9479a83890932409c8ee811b0b9e057416a51d1a3a247263cc8135029605548ee84991e6945e68bc87990aba3c5c41d8e73026a3afc04681f70152124c08d82c3244e47243d287d1255e44fc79c5227907639cc2498ebf0832104c79d92f11e4947263cc8135239246ea41dc14d10763cd42448417244e1e943d487b30ff620f485e80030012140c96f84d508de0e4a913cebf10763cd410c92a4907720ec799919f890e05348a3c43925e620ac41790130ffa041c001839290771e640398cc91996123475f883b080a10642098f3b1e4a0e241fa9147233d20ee3cc8ebf091a05340398cc9199620ec792838908360fd48cf844b08864a5c89092271e71467e3cc8143011a123425f84c50a3a17a479e86391e7120ee3cc8143011a123401e80910f4a1ea43e887fb21f620ec25f84330726001498c92af1e7120ee27a851d10752e7604f90368abb1e6403983870aba3cd497a8d95173a04d405484f1233e3ccc242932b25da3c925cec55d1e6a4bd46ca850302aa39cc0b0848926563c941df92ef0a422e72995c50302aa4ca620b803d264f1154992c4d510824c8e3d6921ca5fb454c0d184f0a5eb03c497a513d8b7e1f922aec3870f3201cc8bc913d1ce604d405484f10aba4bb602183bf00560664803455da2f21e6489e8e730152467c799850d093204d48ee814b1d7e0e1c6648ccb1e4a00f443e87a70f52202487d818101d603242268445257a3cec97e855ca50f0f0c94351e78e56184a8cfd09f0892050c9769036a27b05341c3879900e63324665913d1e4a010c1df841b25de0edc1da900707323ccc29584590d2e10cc243850d0ce212bc24b882b07ea16e42e791e708323cea89ec14d007a104c04887a50f4e1ea487c880921f6467c79b83c3213e0e647998433090e44f28cfc7991992332c70483a31e76107c8cf8f33090e143496d84aea33f0e1c039909f0892475c2468143097e131493483f50a3a467a8bcc799013e022481b81351e6639cc0a68d95006a143407892e30302000c8bc532189aa11441da5125883a449298fc21f01294c7610c81eca63716fc0fe81eea63307dc98bc219262b16fc0f7531382364acc08b5311a6160e4a978c0430f3201cc9568f390c6a4bc2987c00f03dd40ae20c902aa61b0ffc09e8088a61720c490b483b9076060a984c29f0d394c1e112901aa60b130c25f86930d9a19c28d1d1a30f4d4c0e1ab811aa60320a437252fd87864bf22aecf25007a3cec75f821f20361e9c40492fd250e189479c454b8a96157433852ff88a21cac27952fd9c123cda97dd217243a4be63d68834a5ef11ac1d152f5806a4b7a979c43922794bc679b83c11fe94bbe1df909ea5db018c064518381ca119a0eec1dd23054bae7fa9226a5d310543c1483b86de3cf241cc1210912053c26a883910761ecc404810700120e8a973c12f254d4b962219296a5b711bc0c052c1885a43da93bc139242b02a408d51e5a3ca4652907d195006e103c22a920ea4030fd408d86d705a947963c7917123b1476e22d8430a36b02ac8d8c459086146be2ad91d6a2cb066c015501da3de44c2704c41123c91e667048cc919961e64799812f203a476c8b28001000600c478b838707f2)))) (q (q (ReplayFast.packedGroup 6 0x33a9e0d1d71f1e00bc9e0878f22e24f0a9e0c0f127814f0e067811f028601e472c53bf8e121c1437d86950d261a449df93c323ae3e3a9e1cf5727864f140968e58a78b048c8a98eb6a78703ac6eb93c10f22207c3c690150f1e45c401780791cb23f4c1ff8dd7006a1034048921d084205347f584f51d6e123409e84bea783072402853bf8e121c1437d8f570d261a44344806700c20e747c790371cb200c409690430f361ff41c98acb147211dc25c8ac4a77b051406750dda1ee437423140b7816e00aa9d2c63b0c6e3b2a5ebc46310bd2cce17c82ff05da2ff2597cbd7175e2cbc16f8b32975f2f5c17182e917b12eb69d28baf0b162eb25f8cbf10b222fd29d0c40909fe10825f0c5730452185a5ebcb3117ae0bd45f04be7a74237d206dc0db17da2f7c16f8be681b7036c5f082eb17b1036e17282f717ad035e06d80d700554eee017804ca77300c403d53b7881a024a3d1c0350f46024a9dac25104ae03329d9c703098143168099015082e431295ac03125693096070802a984715dc1dd4b0187de0f9435486a70c392bf657e8c2315fe11c45804c2388ea11cc6134afd98462bf423e8c24a763103404a4ff98aee3fe29d7c209215d4eb61f793ab87ba17ca984c67b26114ea63c48880a74f21b442d53a58b2e163461750af806242ba61bc3ef07ca30d635486a70c2530ce01a804e986301141db4b058b3e1afa42fcb0510be30c4239846f186930c66198479186d217e23d885f08ea30c2988c0cf0192094498853a3808201ba5d5cbab0b26165c6164bab975e16445d553a188aa37ea850c03521414e7e0a584eaa73b426c083539ba05e12ba9ccc43909594e5e40e91f8a72b052c048800126e14e4e3cd91710ffa20741c98421086613d426044c7807a0e92260c4c107ba131a9c8c121041201f29c7d171202a4ddc03c538d81c60364035538b8da24d5a9c4c031199d4e1e3e984b2a70b20ac2585383858a20643ea81f0a703103c22a883890630e4c41884aea6ff100404451c3805a00d48e1809120aa01341a380d1046606c4437426581ee0994063537d8062145c101807b26f745c440e9379881a10829bbc00101214dd62df81f2a6e700dc1d153718a1210e4210893707254dbe0949043806201e22fec5ab161517d62fa83df0bf91b3e36584dd208506fe01590cd037e0a52366c6cd0d9e0fd29b6c2bf01f14dae1a4871ca6d3006c0d55367843607c27fac3c100863fd29b2c38707ee0fd29b1d04d208e0e729b0c77d0ef61a24585478587061e129afc6cb0eca1c328afc34d22bd4d7633f84ab0dcd4d6e362871ca6b30bdc12e535782220b5a9aac5c70bf14d4e3658738a6a30564244932d01214d3e246841f07e94d360008078a6974cdc80d500d8e5640329a4c79122f14d1e3e587dea6074c0c8ee51f3839e47cc29e5345a592045a9a1c3ef0bed48a67fe91f3904e1f1a646c3ef097d32262ef8394802b00546be4aed8d3a41f41b8478b8a3a088a00ac015078d12060a1808c820711348f94015879a00540818ebc88af10342108e0b103d040e1e98583080e00dc6448c8d0a2e03c4210881d1036207c41290f9100a1e4440a87c307460e9402884570366156c8eb91311d8210cc24082a9039e1f143e3878b0fb60ce412d8103013e4812081c433023e04d406280c1030212bc72e904b02062bb28f0c49923bf04d48ee4015802a0f1a8a4ccd3210724148fc401587a60f3400a8e070a2e156c8eb91311e4e10cc0978cd30f4242fa705c791243d00562038037235e005428891f91036207c4028791102a0e942b380f100a207242ad91310866120435685ae99a700b4667c12f00f1005620380151c153336016934298fb145c351d19508a7477c21042a78e56149c8414223883e48a2080c7d122e216fc10187e500f6120c00291e1023502963e891710b7e080c3f2807d00f604048a44015805a00dc1c28583267e01e403d811f03ee080c11185090252108440e881b103e20143c883a3074a4664026845708a6159c0e481b301d60a9c0e787c5002a02a406492a1018e0e5c2228251014a451c06ac6a50b5d029601b881b100a0e8c3518cd301a9005673d8c7d0aa6069c05281890029088e111855323ae44c46678ccd23a1088e8d78f428443154c92040d5806e206c40f9015100a1e448e180910746088411180d510dd4d0e03d933fa2e24cfc40e8420a683172c2e48447088219c299fc0370f2e1e6c4028791009a11cc1d15223a446206a99ec5112677053499cc40d2662108299bc7ad10494cc640d9015239d4bae0a68090a3f3144421051df8f2a20928d3c6ff097944fe2b091a6a24b202440f405380a612ca86ac90500f53ce624387e48faf40543eb4f37871214b4295802b07720edc20d90809d7f03dc86a4e738a3a130a3ccc00b2635128e1c4912487a70f4c2518f3887a71e641e98d95823e4aba251c4a31b2a3afc73980430c6a3cdc1e092eaa1bb106c1db4f3b815206640154f25a02a4722739ce731e493cce24c81669ce7104c01e83d3023e1e649578f391e6639cc0548ebf03fa40a490882c30906046a799c3d3023e1e649578f39024a3ccc1ff808d03ee477c75f87a5205204040094f178346033a400c1fd006a44fc10c87870f56023a251c4a307a6047c3cc933107fe3ccc1ee81251ce64774054811b06ae) (q (ReplayFast.packedGroup 6 0x3332a65c385090a103c3c14aff8ac20f4c92d8f4729962bfc7988407299a1424210881d22e2334c0788e1500a207241089243255d53361fc9130a9972bfc79883d3080e1e44a64c81f2799531e80a8874a6f700dc9484affa4b63d1c1e98aff080a106c7a784f908422bfc01a841b1e9e4996932881a904312bc20487d310412bfe39d937b1c2a496c7a383d30a1210cca6490bf0f2a531c06080c50a4e03c4513805115fe02040e483970359532608f94c7a6f6385490294c58096027a9bdd25b1e8e0f4ca62850907f20e1c66e8cdb005a1cec222844d252e0fd49bd807b23b207dc0948e7f093a1c442a585faa98b0f4c03980751c2a39fc206812921064762a61c41726411cee1fc873aa9830efc1cc5331881a4cc48fc54bf8ff2200c80a8795012608ec02754bda55e3d5a992c155082e13f42429324a97702a408e54b9881a47e2a5bc4170121489e9138802a4c71094230461b862e498a30ac61b07ce18520b2d48b02ca4c22a5ac401011952ce0548114a3ef0e2402391f6a523103c94854b18d8e1b9aa57c67d0d8e177437254ad80ea01cc6eec9551bb952ae0da86070d6152a617d85e30dc9529e33b859528ef0aa434e4345868a51daa52c3f307d20b26164822ca94703940b454a18f3e01eaa4fc2690355527649685f2a90b521443f549b848a1d74163549990ba191a576c2a10b2e19ec3ae8aeca92f0d54114549580c2031aa49c68d0bf952463f987dd04b5523e33a85970d394296340825c918b4294462548d8fea1b92a45c67b04b952263b882b91259521e25c8526a90b1f7412e54838d8a1c7aa40c3550c3151fe010947da50640d40d448a38432228a850c40d21424762a0bd0cb0e394626092808e92ff25fc4ca492382b2248a4bfc97f05ee26923e7c7cf202607c40f683d5231142e62439417217201f2a3dc8f90b2e245a882c01f220951e629a92b4a8ef1b24267871ea8e31a3ca3b4107a8e2041aa3bc2b30d7d51d620986fca8e70ca4262547187a20242a37c6ff042951b63e481cea8d71c2c2fc525183f64942a34c38907164f52460c8c3118200aa1d6c0e7075a42caa33c763125922e615c876b117151963578adaa8c71a345d85461807a429c704545f8516118a420c7ad10815176190837ca8b73eac40d51c1a382206aa2cc12f00f9515e8f08f80a8ab049440e87b32849514e13181df034951460a39438a89f04f4046544d840a04cc03e4815902a11faa25c81b202a21da384c7090ce151263178f8ca88f12542745445898612fc1fa87090dee110c884544384c607840d25441826a0222a1fc40d10e950f63389121071a4d3aa1dc20d0115465e1b38131232d50e6106808ca6cf17049b35437808601b2a1ac81b286740549835431807a382240ac815103d50be1ab829482a304e48ee403980720544048487b90f613caa16ce2103fe3c7aa15d2a1089e0322a14c80d0f5a4c1aa13c043076d5096243814d021147163c690152389508e0fd8e20a84307e476b410b858a04ac085408f829a060c3de87bb0f66405404a808f07a20024083541f82624472a0ec2690349506e0ec818b0349506605380f50195505e0948106a82b40bc03e54138abe1534338534387ba4d0aa08c29f04bd3eae2098faa88af145c22b52958aaa1ebe200821124811bf601e9015100a4a5404943d78b7e080416283d70f5e1bf43c3810b001e4dd2991d1d5007a4c8c4065327806e4c9aa07c487024a041aa06c13109fa12148cd540b825a01faa04c02f0725501e28a8420a73f0f0c8b55321890a204c80a84fd243a055401993209f57201480a803d1f560244228939ea80b11e49dd5403806e0e92a00c20900f5479609791e4a7ff039423153fd8aaa17d29fdc12f247712c491d8834a7f30ef42ad916aa7ef20bc9fac7fd07214fce85c8078a7e31c042fa51a7891a14748d3539ba73601f29f7c3bd24a51c6e362871aa7db00b48b452bb808a4aea9f5c3fb07314fa68628796a7cf036427553e5a2fa06aa9f1c02f243d4f860408214a7bf018c07c53dda68e097a9edc2d50235435621081f721a920864108420a36710242104e0b871246ca3dfce0b0f7d4f660909042a433107490c53d581ba43da9e9c28b04f603e2856c06127953ade34a86930d2242b475b84b927974efc06653c5948a28ec2368a3ca2d300d4206845388a601327f5c81f08413ade9e590ad0e121c1437d86950d261a449e98dd71d6e39648b480eb137b00d401689bc9d6f03ac7ab93c507fe050c8a984bf019a3adc24680a31fd642f40a790130f7606042838fd2a7a74f2c85687050df61a4434493d500c64f4a9eac7050df61a448eb8f8f215a1c247ab86950d1240dc72c812d22d200c403f879b0ffa00c4339839527aa29ac5518adb053616549ebd30902ca097a9eac5171fa54f4e2db8bab1fdd4f4628b8958a56f046c95b8116a79f101c9e6c51708414f2e85686950d261a449e4c0cb277f00940d4516983ee06b2856c7090e0a1bec34a86930d224efc8b490370df61c148568e58a78f0b8454d50ad8e0a1a4c34886fb215a3e3c9e1c3f7226142b637d86930e0a1a5438493bf278e1a243489169019e12e41c18fd30a2e42b4513847b15b54f062098faaa2d34f046eb93c322d14f1e08f80cea2d301947ab8f1106fa0d9c72c8f571e2208148b453c38286) (ReplayFast.packedGroup 6 0x48c5ae559983965632739c48d1ce5565e2b983ba8bb70e442ed84acab2b1cc436d559387fe050c2625591804a0332ac7c0cd004a06aa90ac135242920de41b884f10c156367fe86b1109a210aac5c7150ef13f3631a86251f9938562428e14ab130d9c091954508f205fa8dcc0f72371561e31a8e38ab0b113c065558385ee0592ac0c7d1262955fe056802aaafb094412a81a8aae30834ab8557b84ae094406555798a223bdaabbc003281d55d678495738c4e3c3aab8c141010d55be07a80a701915536aa68dfeaadb3d646f5556b83be076414a556980c64a82ab3c44b0ce1559609b811a89ab115426a556381b20a52ab0c0f5014e03a2aafc14f2a89557631d955b8c6637f47fa9550aab318cc3118f0aaaaf18cc31b8f0caaab18bcaa9c6411fd955463118e00aa9f18cc6fe554d8c5e395a115c3550455552e3208e50a2b3077c8ac5549804a0692aa3c26927795516091911caa87121caa15473830e41bc25952c9a2a604d41ff8493090251cc9645543824a12baaa0c0d9015a1c5aa27c3ff289d54fe106941ca327076c8c9553d89261312a9dc1f902460b149b391812a1913560a7848909a954e61b986f10ef10f5e09183d6aa6f02a409a80c8aa6b02a409b80c6aa671264a5d5531827e1302a97c35106ed54b609a94b2aa5704c427e940d20de447293bc49324ed144e289836b030554a612882550355549ea5d8148aa4b0e241e488b6aa470f741f785f8aa43109422750ab80fe42ac1c9551f8d520eeaa8ec3c500d9546e0979216aa330ff42f983ef09794c761ec931c9fff3ffc9d05517881254562448782a5d312142e092e8aa271e6c3c88797100a103c8cc85892805544601b8e08aa1f121c2428e98aa1b12240a78108a9b35364258550b84a2094c19a550984ae094c08d40df81be03640635507887242baa82c1df00d1540e054813704d20332933c49d24cd540694d8cdaa9ff10249b854fd87de17eaa7dc6d10d2a42647ac8710a9f300a40d254f780365072a7ac263035953ce1ec83e70bf553c635580e5052953be14a818b283953561988111066d5336380935281ab1aa406a54a983fe0542a48c12f256924de1ca893729c9336636e85f481c3038466c4f3785ce5242330c6611e6d4d4620b9350a5a7049496952e3824a4b8a41cc40f10714b1e963909ea05307f4814401383fa004a993c67d29512bb61228aeca37b10348de50b9825242e2991c40f264d2ebe209932296672ccc5d754bd880e47e297ed2fd28494cce01e9332a95700bc8b04165853e0592085c487021551fe819947ea91f1d44a4751d588264752a05c02d281543f610590fc9e47100479154a18b0a52aaa35c29f2915131e20984c6a82319eca084c23883a308a7fcc41d1ff12c163468b04a6db03749b648618b122182240c3ff090151461ff9450a8571dbc86d542587f644c29ddc0dd216515262e68548a1031aac840508d8d16423298ec3e70bf149b613481aca3831c2c2fa4ae795ca2afc3a98ae6a22b0ff4a354fff926e0e527a9c0d902cd3d3e0fd90ae9a9f0d3c1184d478e163cc269bc1e300e134a624284d499e708940fa4cd981ba1174a154cb78d32159250aca150c2509261248d28990b14ac2ce8ffe98e300c43f5c40d26e109261248cb68f6f156c1ce47ab903a0c1e20693cc849309243208d4684930c1c6a787ab049231c420687b71ea648c23d5c40d049231c412585b9043207ec88a87870f3e1eac8de47b787f20ff46798aff1a6d0c1e1248c71041210341258f4f20521e1c00094a084933d4c65b8249296a353c31d8d28849332dc1258249023e050409a814319b2321469b8367284a1edc3f581f9060d416e40d91f89eb304e48764f539ea632da7abc3bf22d53d4e0fb8f4f0f0e1e7c7a980011eae49ac6384f579a52084431d8d4e9ea707dc7a787870f5621d42068d289e9f092c126931c9e8f00dc9dd4f3d880e500a798c493027e1312791c21301153b2e0ca80b69cff05548dd4e158a06115420784d49b3f15540d3415182a23cf266ec2bf0d79336e018926a95ff00c49b84151a38238540a88f470a22336c40e917115fe5334a2c4cdb82a252e47a34affa38238540978cdd19b645c487c9459271207dc79183f90e761584219844d088a12cc94b92de82a32bfc6cf840d1d963c8c28b84211036405440292ef1e6200f48ea80911e9e052c0a6848d02a239fa765d1c11c2a3b2c7ab8031081a2bfc6cf86330c463d4c7ac8ff51e624b341018e7f00f642bc2498139015210cc9c9811b019a1a5482d4ecb9d9649b440e85170c5e3d6457f8d9f0c8210847a984071fea3cc2936d1c11c2a52f4791803124d952f657f8d9f250e53528e0c3d3081a145c21094bd1cfe05341e9840d23823b2aa5ec135297a0f4aa76c62f07a553ae20d83f48f33206c80a881d0fa208643cc8874a97b4e94a5e5397881a4e5aa74d13d1039539e05a802aa9cb102427c842095ff2bfc79183d329c700bc22b54e1806a4872a6fc485096144de0979136a9bb085453c486584122192913c3f522130e2c884519590061e548ca5031839a489c81852c987fe050c05484932592477aa6dc2110bf553661e8842095ff3b2c57f8f5729af18ec1e954d58c823d4a369c6d30c25534e513847515a5534634686b8a99f51d43c654cd84063d5a666c203080e))) (q (ReplayFast.packedGroup 6 0x31e25f2ca3514660b7c51b4b59aae224be5ac892f013a2f94608c279050e094412b8141181b03e40634c0b842652d25f2c16f0cba19bc128825702824ed406380552cbe113a497c09d0a2e2d640a383ff17ca2fac659892f091a130c3818637197924be63c816f050609e412a828704a2095c6568163029e24bc063802b17ff015407c4beb892654225f2c1470e16084ca854b598a2e2d625eec25304a22f745f28c1105be302a5f2c25304a20b9417b8bfe97bb094c1288c05181a0bac60c4b5999160a0c13c837704a609445ac8c05181a0ba41738b6b2d1e2faa5acc25304a22d645ff82f505e62d8cb478be496b3094416f82e305c22f745ac968f81020272b46d01302155a2e06482b10199451e1fe91470e0a17d2b44c7bb0301559605482cf2ac9599e0989666ad0f10cca8156858a421deab41c6990ce15a063ce87d30a1a12ca89cd13907a559fe09693cd00f959f605481489d0b0484742567b81560332934c3f9070e0514385909f0892475c934967987ca1312b3bc0cd004a5072b3ad09f23ae156c1e651958a6a46541ca56738dba12ca63ec02d18f959c61e69252aa331bfca8c566f806e207440d881f0ff620143c883951e7a013c29a8567039216baaf3c3fd2bcd59b629a9518acd71bfc2fa5511815255928d1c385090a468c9bd5237a46e54420fac00f03e959a615481ceaccf1b8425951e9a52e58921b2c36523d159963198fb4acc704d49025661a2e220749d0565f870e4332b2ec6230c4e3ebab2dc6231eb51806244814f0242105485e807900221e5c40995170c02135ab2cc5211589595e06e8466a79b45c49e651818402581a62cd1810209315e62c8c5705294e062819380a44f12dc06545e98de61c142f49226a0f3196c83c563f80621fecb1f5059891a0ff428e9058920b2414a5e55e78e16579a82cc6ff2bd11c2626f84628def1bdc384465f8cbe4162b2ac44301560322ac7c2692b1d594e09781211aed594651b874d149104260828109001e0f540f9564fac9e049c0998ea6ac9f39ec0948f42ac9b04840968e7aac973ccc08d5649945a1624521509b829a426ca075647825a04bc7a1558f872a0e4c29a84332b1d591693f9178ac872b2c2c88ac6ac8304cc953563f872a14d42fa41c3837e070c14a563d87fa17d4a919479098507c6161822503e158ee2068930ac7355bc0668257052958de1e385b6a67f101c99f5635959611ec512563387de131297bc03125ed573e2e095cea79b20749e65163a2c601e2b18c41713fd51e608f9478ac5f21242fa562d86260332a6cc3c10769336666c94d8a2c3200c3ca9160ac5705e44ff56298dda19c2b13c62b02a1589638583fd0bf5198e331844eac4705548e45613a02a584a970c06d25c201c2a1ec5672879588694186bd0d1606a2b0fc3530c31587623593c08dfb104c20f86fcac37104c2105619826e4772b0bc6a90d4a16d2ae7c0312b9d5356a6a82db0661585612882550349482e07a920aac273d640a591c8920b24149c45611a036181c263560f825a04bc6cb560d829a581ab05c11b016219c2a9ec92d0d7a1a3426252b39eb249dc959953caba70944ae95609a2e21eaa0b9c03100f645c440e8797202a10344e991cf02e64de28f6c51d23d941c68388078ac0f0b149ba800f020958163b79282a3c7080cb0051d9881a207440d881f22e240543c891d9239e05ac8f1560381d654d2b00c517126157fe1018a78ab17195432f86a72b1557f609981271d2d57ee02183b8abf34aec22f83ba93ff00d44ff55f78d4e1852256c4850959470e80a879123853fde1348ff6abeb1e3c3d291c2abe715d430a4ff79fee507297bc07b081a00f43cb8931215e201497b55f184ce4aea94ec535253957be35286a70ef9034610190e4809b106401a87970f3640543c880910126034402655eda3ee0a52af5c2f714e5573e20c9437844a27064e0807aa49b499c08e486f80f61e7c3cb8787202a21ba855c7a710124752437d5cf01250d1e1e09436844f00c421c8133215503460688347044e21ba3e7c2c5024e1f3c92655e9806212f42618433023e42aaaf3c493027e130aa9ac2692a690dce1b9872f0ef954f609c953cabcb12d419944d58a06135296dc46b25b5578e0908180abc30fbc2189120a9bf13f4a6f55318e0654c2aefc1fb1261577620484ff12614ece0a293b2abb7101c49855d9869a0c3c42453f3847629c285ec12127e642f2aebc38d031a00aa85ec12121795756441871caba70ab414a55d18c8619047f74c37986e438aae7c00b26295736055844eab9718947df455da2421572ae4c6110b5d571e5da82daab8b099c06755c3a1ee13ca945d28b103957063178fe8ab7f18cc78055bd8c663be235ac29523261ad42d755bb8dc204ac25855b9891244f2a74c48929d156de3b3822eab6b095c12880c6ab670d3c1bc55b1858649daa86c14b1eb11ec6091950d0f62557a8bbc4fd281a04c48bb55af8d2e113aa9fc14104d23fdca9f55ad84d2050406780cd01d6009402881c92a7d56ae22a89c6ab53002c9ba55a78c463c12ad2c6231b191cde242913c81df21840d980ef0e6d50f610b8614a70f1bbc37d943ca5e74bcc1e893708fff4e1c3ff55a38dae0b62351c517005e101c35155a18af20eeaa86c2c52a19567e3fd8f34ab3b0634299559b858a) (q (ReplayFast.packedGroup 6 0x31b455282610c5e318c64b8c87024201f48b8881d15e61f5c67a4c6d981209843178c6318221e743e98c6d1a7234045798cf49a0304bc01892f298db09843208c7f0b8e31b42028409080e18643958d3f21ae3412636cc1122e220748fc8c6c98e7016c0154c6d98da171c130864118c631fc69890d724a23402636cc63023e04bc0908af7190530466318c09192e3042631cc7f150e0984317864118e631b42e390d718c6331c6358d43a97a221440d4c1180fa047c1078c109a17352c69d8cf90e163122199c5f328f20cca663cc091967171c6564caf80624ad403d811f272532b6107911498ff0a14141822898bf00bcb374c4987f2154c2f94435886a20423ebd3a120b2350a123c7d7048d30261308c4906ce2a1c141827906ee0a1404e8c0898932a1c1308c5f189232b46639251023e048457b8c7e995b0a141418a29013a08a44514c49950e317c1308c971892329e8728797202a103443b4c9783ee325c543826104aa09440d585550c8231b21e8c3d11061325e0fd826095e7083c5794c7d841e155473a4c0984523022543cc7d04c20a141418a8704520864039825504a240f410881a500ae01944ba90cc98fb09845438bdd172e18ec6854c7986ce22c25cbcb9710f9316e1b3895c98230a0c13c825304a20cbc19a870106fd2a1e04f8285050608a481e8b0f04c20a0c13c83770432094c1288a85150e2a2416f8c10988b08f44524b0f813e55c2527cb0f0102293a608c63b19a9302610c8a8895372a6c55482eb1579300e1088af297bb01cc5144b9b903a4e3c40d4afb95f6206ca5c47e5a1f210342888125090e1f942eb84b0972f40545b6c81b060d2d66206814d239e1e9487c80350a22049424392d3096200442eb87e496af582403e4afba02a404c84d4af785060a1c1298257022a3ccca844af583fe573a579c25504a215840d54457805a115a578c02f0fd5208e3c3882308412bbe2038c7c95d30ff4956492f805a42f409080091d45199609e8bea84c305bc4978389219a1994656826109ea00cc90e901510364de2497cc970cca09845748c450a4219bc1438469192e32b40b7828304a649dc63c8163029e11545cd8a59125624ba574c665195a098427a825315d2329c93b8c79029e1224991466b82864ed2332c66b188a19946538ae9881a094c8a4933118b6052c0a6952d18f119ae0b7866b192e28a61c48043219919ae2038665194e47e4412825304ae19aa510c29905be417c42a466b8f5a1ee484d91c918f2052c24c811c8ccb0984141827904a2095c28e837f197a288433280eb244e031a332c66b04c213d4129927718f21994645836b024628a454f8143096e316c0c387bd22e2410c87e8c910e7632ca54fcb6d05d62d72332c285050609e4332825304a20514af2963894530a1414182790cca094425c84b52c71288613c82610a3a197435e8cbd05060dfc3358287188a03e40788a9f19162884511875d14512a7e129825106d644ac57b8afb05d212e45744a2198220282335c65d050609e414382510cd60dfc65e8a21188a1af407c80f115ea1d745774a218cd632f4141827906fe094454f8a20954b04fc5f54a9f953e19ac141827906fe094404e8c0315e632f40b7825504a2095c015805515e22bcc0b7825504ae00ac206803306d6322c0bb81710122405440d825129722d5c0a38ca6953f0a0c13c866b06fe098427a816f04a22a7c49780630712260c46f8c9702e22a8620384211e4a206a54fc66b197a0a0c13c837f04a2288654d82510cba09e435e875d154919ae510809f0cd52886510866b153e2a846568283050e09440b38155172d2bce12889849543018cabd4a9f944232b4335826102de0a0c143825108662a846538a9f18f2058c0a78925125e2e5a550caf3023e04945508c7895e732b40b7828304aa0a1c128825702ce055497d8925006600aa550c283050e094c12b816702292a7e25b8bea944319ac130816f04a2095c28e8ca71442027cb2f8055013a10348fc881d1036031c3d99015026a426c63c4a21994e05bc32e82790cde0a1c1288c91089e10e46048987125e311407c80f115e524be02c90cc8cd709840b7865d0cde09443358ca7144224bc648844f08722a7a497c92f2cbd288613c828704a2311407c80f1144124be32e82790cde0a1c128804321ee2a8454e805d0786288435f8475154919ae129851d24ee32b4141828704a231e40b1814f14a109864978b590cd6145c141827906fe1cf41bb82dd18b6094c1288aad15462f7456e86c70d023cdc1908caf0ba61b9443f87dd04c13cde51f812f0242329c5f58c78995f32cc1018a7c97bb1c0c1928ca7025e28fa335cb5918b624bc129825117ba322c8a0946f194e14440978aad154628fc14c969115ba0cb453e96930cd63cdc42a466b8cd6197439e870d0c7a15546575693a8de329c288892f16b2316c0978a3f17ba322c8a0969115ba0cb4a94569184a22a8c14c8253155a5a443ab8854ad231a0482f546f925e2f74645825304a2145ca3786dd028a0ccaa37cadd0e061c2c65e86371965450628b8ab697bb2d64497825304a20b745ee8aa915362adc17382eb0a36144453b8abd197a51bc6534bdd925e145c1298251155a0b7c5514b59925e19ac32e828304f2094c5ac8377191640dc653851117ba1c549bf81352282) (ReplayFast.packedGroup 6 0x475c224927700ea46e406683570082459293ac8052c393cb601892cc96072c0c73fcf2d0a2e49d2581c40d160638446cc9600960739fc3c2841b071210340398307103a206c3e89015281e3d0c24683ff09020fd40fb85b916063b1aa07c307103a206c80a87b31cfe1e1420687eb2136000473d8091280b02a409a93978932052c08b53478152593273fcec72742206c80a840d1cfd4cfe0a591dea4eb1034210881b202a21f4763521b807a1cac20f8f4d8c32184c10b856724e93d2e0178f49081a108401a943f0f4a1e9c3fd8791280a0e4a7a4c035081a304279fc40d268d3ca620b90150f06003490e4f1b80e2486c0ce80c69d87503c001921e9cef45c49cb4e0d888a44826ccc20303f63b1a3c2c3d31b321e1478d8e0d1e7e5a5c7a5850926f2206c80a92552d323ca2706c3d30a2e3d241e98ec31e525a547069379103640548e4814b1eb2048473b4f498f0a3c6c1e996951c1a4de440e917100fa112439d96a29d8736643c292ef1e351e161e9878529da3d34b4a8e0d0c6618f47a581510b8e10347618f3f0dfe495c698853503ee32ba761c3d32d2a31c47064785ad2a383401894ed1e9a36641e98f491fea3ca42038ec32d4224c4857807b0f0a18ec32184f5086645c429a8f4b02a2546440e933ead47080c7a556a1ad2a07ec7065213877e010c0f1855b00de3d5c1ce83d924255a56b4a94eda9da3b0ab4fc04320315a761e190eead2b0f4c7618f4d2d2e3d2c94a9694a37b20748de881aad37053458c569990fa3b0ab15c211090135460c685771aa1336629a9171103a1e743e98511025e336299fd1f91e7d366604f8d99267e58ac7a5969787a618ec761562b87a610341fe840107f23cfc7068f1b005a4dc299fcec307a64cfc31d8f4aa67f5a5c7a4933f1e360f4c31786431e9a05442e3962b207a3832b15c5550bee495c0fb962aad2f19041e9533f9b325a5c70683d3005a190431d8f491e9607ec03d93ef267e3ca2b4bc3d30c7640f47a556958c823d22229c40708a55a4e10885f6ad23285411456818c2628545de559fa406567c3d2566f86de0542b2fc12f24a158b621c812f2d024e22b15d5071e7d5846a638796a63f106498f49d3805a080c4e95437840650da922d429286102b623183b4808b011405683b501ca1c5a618cc312489579626f9244ab07082c1028f1094ff2a0c2ee8a7e9f173e2c7c38f8f2b0318fc76b4f8b9f163b543188eda9f1718e431a8f8aaacb4a0c06350a7a14e4f02113c205044d3d3e21c8f4eaa03121c27b8159265153ae82286970cda113aa5bc29b16b951e600d806ca8df198c337956a987f1d7461f4c1d8e8a1d343a08c1c84630d6c1184c3f8eae30fa123c219048e21d29edc449259147ee3cd87fd23f546ee3d291baa76b10cc85b5393892604e425f52fbaa3604bc97d883500021e84667538f893a5592963c1eb02193cce05492c69e633ccc7984feb90123faa9a3c4ff084244948ea53238a6a5092979d42509e217b426248418126210426952c189325862913c41f0c2d21be104821910dd481e2e583e7008653042a58425076947c624c8075071253aa8e7c81b202a3cda8dec7b3202a426a2f4c0730902050c2f451a78836469602183b7190a01b28b0c7a5100e5842026c797202a480c026514b9e6a00bc01a9160a26744cc69f51418c2618640e2912b869e08a2886c52706fa2ada87ec213219b1c049aa50bd8a4e2b1285ac145098517a62f484c280ff00b403f413b827650e2850c3fd234d14c60e085310afd3cde0a691c88bcb47c42f24f33828a02a4b1692769e4b165c9844ea381ba0eac07c92c10afe01740e0802a9ceb0ae434587750d7930ee3a9958296bb09749a381d2906f1a842948836966702a48dc80750cc619bc5da80411666030c07a82952ad6062c0d4802b0d2e4422599c0a9176a4a84a9a844f084e4f6a331c6550cc519be337865d089d2cbe5978b3316ba2d4c1708b5496bb0bcc1738b5c9837306c73a8c170e9a30ea73ac74b0ec2307a60dc75d0eb61d1460d4d558a022b4c56d846d15a1354e39f8abc9aa317242994d45ab021e922a5c54b1ead088e2468223216a1fda69fc38707ee4d3a69dd2cf00dd34e62b081a69a630ff437f93549a17027c5dc4d05805a103485091d92c564de24ffc035029a4b4c00189fe9a03101c8a44ce1806a52da663c68d0d791f56533823d14c91ee60fd945881ff1ee43ea914a81fb098467040a587be0f741a9834d0db5001e20680a50f4a16fc10191a500fa00140008007012203f407f920726e931b68b8840d0406469403e8007023e0402052d171234a001c0524c63850a09e46318c6d0aaa079a64bc005204531fe20f910c98db09541288c6c98df14d4a804c6d842206aa631c25504a208440d24c11a66e21d2604c1fb2b9d2a1e2e383fd269d0cce5558a9d05be2ac2130c26104320cca542c81d103645c480a91bc86670ccc5438261150a07f40fd8c6e950b0984543809d04a20a141418229150a0ccc538821505ba190c31d862f0c82354c6a88d4502ca2a5c28b8a910eea1da45448615048a168453247d78fba2222199cc6318fe3024130828304f2190c31786410fae0dfc6aa8d4b0b8e435c6888407066634ec8418c108667094c12884a107fa1c2c1998d0a8faf31b466387d6990f048492847d79812))))) (q (q (q (ReplayFast.packedGroup 6 0x122c1518edb0c020b1c29b9006858f3c44245860105463b6c1fd8387008a3c1c65e82c7198246d431185570ca63c4c9f5841f088a15748d446538786027a29bc09f078646d2194c3292cf5122e30082a31db60fec81b8eff28760544a208e6f058a5154a5c42a38c0210344978eff060e206c80a848b239202447748001054651440a8448b82960534a7642a387061034300892f1dfe011478383ff060e206c163841b091a0e241fa85b90f06405401c88250f8620743fd8517028632fc65d8393072a10cc341843725923d542628e6f1d6e0534091848b0a6e024404a81830302194c01d82a3067a1f9a497c40d0c02011478394b9103a206c3d99015213639bc24c939523bd180e85b917124ea44ea300ce030c0224bc77f46019dea180c76d8e0320b60ff478891e31b1e18047868bdf25ee188c9a38ee8a0b742f482d8ee8a3c73bd470186031db600c465f8cbb081a05cc30095f503ee560c3fd8151028a563a85ecef51c0642f43018edb00624b347378f592726052c27a8aa0a2772074b0d505b858e0e240228f07091a106c1fa90bd1eaa3bd43018edb1c0632f4660840d2276416c94b92d72c020514a54513b808a3c1c2468ef50c063b6c70182c715d2478c78850bd808a3c1c2468ef51c06180c76d8031197a0b1c66084330886112c1c987f9217a3c443118f13083e128c89094751dd142f63018edb1c0600c421983930ff6112c22180451e0e123465e82c719824a5c85e83f5269e106c78991611dd142f62258cc1197a110c94b86031db63bd4701838922123ba437984070bf207dcb004eb7997a33047888eb7252d33ce08f90b6925f180c76d91fb1c0604bc30190431db5180e6798ee91c06180c77f892f1dea1444680809d1b1e0f0c85e505b9e223c4c3118ef499e724bc77a83bd0c063bfc04e851121792fb62e3841f251924be78686031dfe380c097892f1e220fe45f6850d1dea494c1df8ee9080e47e440e881b22e243e4402807900fa00040fb8e091e26158439d85c70bf610ccb394bed9c06180c77f8d8f16df49f4669492fa36a3bd2301cef50c063c448d791b48c070b1c0228f071dea475c1c38a870aa6555478940fb8ff64d22022c0451dfe3bd4204815501f6380c0978b9b23f103ee0228eff1dea13e4264852301f639bc2048485026a180c098815118163c442df8f2920b5180e0228eff1dea13e4264852301f639bc09a80a9147e027c3019217086603240318b6e8c07055477a80451dfe13e42048485291e3ba4415901510263ca4301809509ae16e478982170e32107430c40fb82aa132407d8125218a05843dd882b14b62c640c194df013a02040a08b9505f60542411c3f9298118063198f10808b011477a441582425462022c0451cde053ca478ee92742207c41287910f86105476d844925de363c497913b1c06048cad68150882b011473793a1103a45c49ec8e0302864e8440e8383091210245f693a1103a45c49ec92af1c050116283948f1dd21054789841d09920b1c7ac9277092604e40a5835715d23c440b39339008a363c1e086331e19105677a85070c0239bc20a928b1b1d10563008e6f291e3ba477a8507082a208c1c482c70152010c015818924ee0b0c2e08cf2a5173d640a593391de9180677a948f1dd218049458edb077a55563138f0ca517122477a841507064a2c9d046019dea141c84f8edb2aaa380c0188600aaab3bd40a192af0c463c42a8cd0c50f2e4f62a76cf591cdd523e79f8ef4a8c300b49075445a8c23cda229c03708a534fe8908d3ea81f3eac9a6c3ef28e9180e80a8409090a180a93ad2750f2d4d1e7fa8f1297db44f47884bdf84063c425ecc135255d0bfe5ef8bd9060a0bfc6034bd997be2fb41818bd897bf0be417e82f517bd1fd63ab82e506e21fd4a5746eb8b2a30ea374c6e90c9a1baa157c251055e0a525fec30105de2ff283ec37120fa4c22600c2e105f60bcc60053258c463b22982c27d051e03e2981c043077e48ac036904f190a57ea932d26527414bf604f903c8a970fe42a552f5877e010c0374d9983fe36627e6c63b1f99484631d9554a40318ecaac51b58c76555a87ec13525f935462a68d50a1df02a498150bb880243f27aac495236930de20f8c369ea300fcab04f438d1a548279dc2a9291d3c7e07295e49a47098469140d38826034a5f0c41d17c13b1e0a294449cff01d49004e7ba57642ea708c3ef2609366e0fe921099af14349cd4cd581524c0c5994b03888a46a238bc11f25e91b5e1e98b031e3e39fc7a88d9b077e427c73f8b031e3e3d446cd83bf00860e1c7a185110e2e3844039900721de3b1c7aa881d21f21b5c0928f3b1cf51b5e1df900727d61a5c219804300e619841fd8f43070e335c66a9217095e1e14241848708360fd473d83b5084a19c436b9214a1df2c0c78f87171c223d0c2788ec71eaa103440e881b0f66405484d90ee8e2f2c0c78f8f511b36335466b87172c12366403e4f559ea2366c73f91f90816503c7aa5321a6424c943cb934c8c070554794860301293d467638f5129724d1c7a14f5196063c7c73f881d22e203c440f879100a23d4476350ef826a39ea7a8c1cd1ea20ef48e990ef1e86334c708543f8e4a184aa07cff5281d3d267a491f8a81f19047a853479cfe2c0c78f864123a63d4238bc11f070e4d1cb2696470e2e) (ReplayFast.packedGroup 6 0x133c2668b80962f2c6458b84cb163932f60168926837706ec76c86231d9d06ee31d86251ee106de0dd81b6846306e41184c8f8d92432c10d936a9917332c94992908e6f44949e045e988e64f02223c14d218a5a220a9d1a7260500561e98517002a3af42038421103640540a98ec11e6e3c948e44015888e37c41e980151d76054c760830725de35f401691d8802b054c760816f002a323c64583d3081a145c183881d103645c480a90371be234144ac93d9208635f42198e5d023e124c7ac91bf015243bcab7814b01ee472414a91f71d79111e0a98ec1002a40da0a9c15307a507c60aa84fd090a4ca20a9c01503e23aec0a994b90916207472e91712cc637c46698ccf1afa00041df83c3088e3af20a9c1f11d76103400a81531afa122c8a48e5d2cc637c20a9c1f11d7600540a9806b00e248ac0198ebd03c6111e0f88ebb02de005476294b90916499440e881b1cba1e148b888052cc612647048df11d9251645f68d9882a707c475d840d0a22128400a80eb088e37c409794b9158a28e44128b9b0a4e030405f87c302a61cf45608a9d030e10ec14c90c8888f0fec65e41f1881a47e400a881d103645c43d987d1202a4e2484d8df11cba04d4a20808726fe0f740fb86d723be48540a582c32b52024200ac4471d8200540f88ebb0bd237c41e98d0b1d7a1cdc1e094b909163b1440e8e5d0fd610e43fd813520620e4429c86d68e6f00546858ebd00860e242f48df107a6111c760873700de122c72e81352545342e2f48df107a6111c76094bd007a122c40d92651cba40543c2813501524e5c8e44737802a010c2238ec107a607c475d873708a20ed420d878515e31fac0009264902b20d43e181808e6f03ac1e9840d088e3b0428881f11d761b4e21c881523f117a61e981f11d7600c422387eb1d8107c62f4881b202a0f4c20684471d8220743d9909b1cba02741fd8805070e00546478c8b21fa113422281f1077e0f0c75e8ec5007a47547048785257a3b220f8c09d0bd2206c80a83d3081a111c760881d0f66426c72e813509e207dc87e8445089a0fec3e88387191e322c3698785257a126476492150b8207c2369c4471d8217a440d8485175e3ca475e85c12986107476445e987a6111ca5c8ec0802b026c1e980151d7617a46be4015802a401c1e986d31d7a1cdc2b086d68e6f4c9420384471d8247e480393eb07f60e1c0398c8f19161cdc3c2841f15e20fd424a849723dd2bc634b8c8f1916383239bc407103a0e1422387371d811b4e1e98015200e4fac34b83fb00e6323c6458af127de1b5c22291a90c463b2420e84a3224215cc3694af187a63b1400a925323c500561e98af11d76342c00a83bd233a3b1200acaf11d760fec00a4af19afa111c760802f0fd60f4a2f4c44715e23b02223c44722763af2223c4471d9217a475d83d31d560f4c76493ef0c4e3b12223d0a11be217a475d83ff00e6323c645913b1d7a468c9f59007088e1104251849123dd478e31986d6a34744ec75e85e91d760efc04f519d8c66084436b513ba2761e1479f83d2a27717a475d90a11be244ec76490bd883e42f289dd13b07a61474b13513ba14237c42f48ebb028611248d590bd891a0e1c1ff80730286475c22492f3097e564c28e86cd233917a61e990a11be242f4246913b1d7a106c0a185e90a3a4e9495786d68bd3050c1ff807307120fd46478c8b191a17a422584430dae128c992513b891a0c1c40d90151e6e472472e814b0286477285ed0a11be21e140aa83d3081a0e0c1839265103a206c00080090f661fec80a8393012a10cc9648e5d09124b1ca8a50a180ee027282dc417264140fe0aa9630a06300c49578df09e2700c494c921c9a0b0f4c89b8ec11a0a052c0a68f129e9b544c95a4f2582963c4e7ac8e5c9e2328549a94f0d806204bc9764f07805e4a6c8724eff807a104c7a64ef58d7240cc34485f28fcb334c097912c802310340a692d3012200443f287a49dd3055498f4edb881a1fe43fe9015100a207c765d1c9278213342104c6d815231b251eca45147a3b6c52041b7836e00aa296c52d005528f65228a3d145a3cec7928597148e28cc34e86950cf23ba251eca45112a224c0d08a332612160c2c58a39148606f483083ab075e28f49e284751d96286a774ca3b0186286c23e8475147228fc51e8397096a548276dc6770b221a7275bd18321021184215811c910718243a283490d3a220c39043d188720f449b84cf387fa123437f90a1098610cc6794eb387064ba2755c6230dad39be288805380a647e2701c72f06b613ba646c3df1919363e33d930919834c0443545458a8a4a5c37c85510be915162fb85f90aa21514b144cbf8f661f44b034cbda07e4faa429c4df2305199e3368667093d179687c88530bc932ee21c93f70965302e20791a297bf19b432c844e978716345e14bc182aa05347554afb8b2e162c2c88bc0925f168c30a47e78b42424a324c6050c911efe2ff90008f071824324c71d0c92194e42e888a8c0305441628eb28abb05046054557890a105c01a8d9a8a6f00bc8184045808a3bd207fc0ff10690b1e09292e3029a000c3df8180854712648ef921502ba04ec97840458c02011478382a31db60fec16385371dfe050c224848d25e514de163860104220a8c76d860109e2180409a8e6f0917103457d42c79e22)) (q (ReplayFast.packedGroup 6 0x23f600a853511fa07f42fa86d691fb0ac406188fd167e2cdc5a088ff165a19fc11d8b1f0326539c02d81e70b422cec30281b50bba56323f0c345017e02948958ccb0fc2005458a81a116262cb411d8b1e962b2d945a681e916712c4e0fe86d70aaa07ec70747e1817e02946658b8d0336030c66580a5017e1f8495e828d1c120ac407c8e0d00ba2dd2489cb4316a20bbc5964345817e0d14061837d20620ac41a2912b014a2e041be873d0902068c81b891301864af41a883391c12332c58a851d01f2342c0308bab0b6e2f045894b1596c62e1c0ce86c91649244e1a2807301860ac427a928b206e12040cb8bff29cd0d1605292bd06a20ce48958e091996030c5af8695017e4abc38987150e7a1dcc3b886c318562c944898b91162a2d245be8b7b16460d140d882a90476165c5bbd46d11112c965c38b4b16ee2e0c59286790c1257545e24c2b817e06749768086978b165ca3b4b9196be1a5405f92af0e261dc43b992bd0e7a02941a8912b1c12332c0618c2b12264bb45e2847716372c6c5c88b4f16560d140d8823b11121f24a6281d0978b44ac5e24c2b817e021c0d1819d148a19e4441ca3114922dcc5168a410b22220a589cb1300c628aa5afc0bf258644ac0528b5f1462018c5a34b5f814a02fc96180b516be02241ed80bf185628e25afce09014a4af414680bf2586332c5af807300c6015468294e7032e3c92682c073018600a47064b5f9a0a021c0318b5e9a0b030c03981971c1a015451a4c2f948229142ca8a2c985701cc02e8063234e00aa5f7c6d703f237fa5c0c0bf17012dce51f8a2b099e29225b8cb7316e1029695e83511996047ca5980a4860b30bc61540a5814a0df43b9811f22563824061830517de0f7c04680c3014a0df43b9811f17de468c6ca4bef8186382489580a506fa1dcc1828775023e4af46828d970346384c5f786d707fe4f4c0448d0b00c216dc5d581231d5d384e20085f29b2f02d46cb4d058186382489580a506fa1dcc18280b50eea34146cbc481023e01cc046808707b6027c030805522ca4ba2682c0c31c1244ac052837d0ee60c143ba92bd1a0a365615881a30186332c704912b014a0df43b9830500e61dd495e828d032e067475e8e5d1c1934160d180c3023e0ffc61493d30c32022403180610b6e2eac682812329ae0052682ceb10c463a6a182c11f1bba468c6148619060a495c0d183fd0bf130a61ec9678814b047c95e83512256382466580c306fa52cc0528ddd098232348d586ff0c320c161828c2902463414312812d1bb534160968dec985300543128e7d0242384a182cd050dad029666592bd06a2047ca5980c300e6401426080a507124b0c02194e724ea018c18292af17df365409886d6860b047c26085d3032e365c8bf851717de0c146145275823e469e0cb80869b2b1b5c0918ea6814b047c8028ccb257a0d441468e09234e02946ca9274814b01cc05a8351051a030c128808d010e0f6c1ee8ad3014a0154b2b94e7086209bc971c18d0ce149d608f80c3098201cca5981971c1a015402e8ac51b2e145c8bf4e0d84de02d412894e72bae0fac1f694691c19469e08f807324ea0f6c04f8049234e021a93ac11f265d4016039811f018649d481b84812516065ca738055200949d608f837d0ee2332c95e8351296649d497192ed80c2027a971d2bd06a2332c08f94b306fa1dc493a8073016a4b8c04683db25d2459402a809ea5d33af4031809ea5c70df43b88ccb257a0d4408f94b30346342c75e5275823e0ac40398089010e0f6c0d1819d032e49d475ecbab0b6e3af26cbc0151aef535c36b4ad59aee358c0938d9695a70f641ee84ee94b32b4c56a8a61099629625e3cbc70f094b1e0a887850a0a0f4a56ac4cd099e2b5295ec2b106ed1f3e0ff87ce922f140451f490d921a245a5b0c047083a5682489cb6116ce11dc5b1490d921a11dc489529b9bd2383c0958e42a533062c0d3528b87b60fac25f4d05ac9a341293ec387078d49d672e94e6a34f065ca734b81999602d48d3491b91fa0fcc1f087e10bf22e0448d51e3824e04cc75251d9883216eca1b51a7822a52ca8d1c3df2c6546768ce8aaf05da2a0a8cec30505e229d289dd14507a543261ec83b695a72b7c56984d114b54286afd83b5083a0e02818d4890eea1302792c1e916693b262aa85b69d8b578430c4ebd9d7a39e40928f409d8341dcb344ebd8262048c7524eaba95a24225bacb7516be0bbc59a4bc5978a0ac49ef4bc5817e160c0618bab1d562eb42958565070e0e645e283d907be382430c857c9d5752b4a3d4b8fa3ee15f258bc5790b8e10747048618934b26942cb858b16512696595858d171d04561a8811492d713b458b87848fc31f844b589a505da246a72ec05d01f1383621886db0ce1382635383532ba5381605a95d729ce0e242bf4115822a057a6f8c52b178a0ebc2bf4d7d80ba0ebc0244c2f8b0a16446174d0b80c640125e1c5350b222f0a682c1231bd530f61008e04977f1cfc5df4b73964216545b94c2da95a224a47cc9170b2a23e2615cc2d0b1630aa2c4cb8f0b122caa08ad64b02292e365c68b6505de2ce25e2c1c11a092f0e4a7859314092bee57d8bc5178630f2255c4ab0952276a682c1c729cd220e154888299970ac41a683769703178436b4b1d869a0b5258bcb17163a2dfc2688b86963b) (q (ReplayFast.packedGroup 6 0x49d62c88164a4d70ab418d83769a170adc883837f05ba342a934c1b303a9492e24684c2a14b4aec1dd492b803e031a14ec29d21492366495893308ea2362911c68516b947ee15c8cc6a3d3009c06351b7855a0c6c1bc51aba18e54ba0e2c613038a18628d4c5310afe0e34015515b8b8e184a808c4430896456a437c2050dad150e37685f283df082410c886f0b7e001400081ef202221d229fc53f0c9e150a2bec57d1ae9469e01891fb2801451e10785f49af300c4a004d73841e47a2621d1d7190647ba620c4910d9a13122bec11f2ca604b46b8857d1af618ec6b7457d881a01dc04c8c4318821c2c2be8d73228e35e421993d09af30ff4262848d02c235e48d1c15514ad15f638584490afa49a28a3cc4318820e3c1e78c83041e15548a34f2584d2564479251158dea1c1c39d8561088a4b8c79250dd9fea3a7a86ccadd15b61d4c55b50c1a06653449e143b38d561aa41d9506783ee58fa818c5772b39405e8c5844122424d92798c27f04f6059a2f3c5e70bd60fd2664c3f708923cc25f6ccc917d9084e1f683db04263a8a802c24507d6009c44e808111f60bf41718951127e4c4c8284f3587b60fb42fb43a99c36083c1d44f25841e527a762c14128713af61f6838d07160f8c2ac859b287e19c2751ce1b0bf13a16349844e9cfb1bb437c91089cbb0fb41ed85f89c371bd438391089c1f100404f94409c1b0a2413d81e69c0b00c438591150be607dc94e44e589ca4ffa6f8c1b1047659a2305c1b50c161ac26cbc35102cd365620680911afb4cdca5c4d29881a1fac8fc80012445342e39e81649a0b126408b4cfd805e00dc027858d1e79208627c84851041323e20f87f9269a323a569c5bb081a080c11289c1000a0004569931499e745c4a2c4ce18272124c7ac90ef02cd332e02183c100dd327e0549312992f00d4206802f297d03ee40e881f015204d407d4c8f8ff21ff47d5881f09ea586a641c0ab1905322622c83ba990705141348443019931ae0e68a6498af090c51b4c2fa71a059a615c3ef25ae4b92612c51d19e50ede01783b68a6f00d429b43b7a36e30ca023c0470af20eda610c62f2b1a3cf23ffc6e11e6a10e43ff4bff8a6a495a5e0c037299e013a5dec1fb192e49aa2a5c3f90a961114a604b91806204a42438830971b1bd43384b8983f6249a5c3c5c70a4231fc2934b81945a091451b4b7d8ec64d4a5bdc2b90d752de615c8775198d2dd61a98bbc96e309a49e54b6786b6558a5b2c68126b12d8e3468cdc917b044445e40e781ce30925afc0d700a92d4634293dd03a52d3e21290dc969b07e49b34b47a55e0ffc2b0873b268212eca6d4b4388664c8a5a0c0c9019609a40a44b3d87aa13dc9cc4b3b896e113a59cc4b5089d2cde142828304f20a1c62b812518d52cd6097812119052cc62dd841910312cb601a93509653319c5ee8cfc964b405c6704b23829a28aa590c633005e4bdc06987fb19112c7e60e8c3f18412c6e1308cfc962f13f46944b1585be0592589c3fb28752b4e80893b6955f098464f4aa7954e0b7c55749a5877a48641ef85cf073245ac21291a89237090477c490d83fa080c6f949098db6442247fc4992a2123e67428e1a91070d4c39c487986a61dac1bf47e1824a5a6a2c7c14d17350fc61f883eb0055015613480548afb0f841f884c48a57076494c43a987b60fb42fd4381a9e62b4ca7e84ee80ab0ac402a834585120dda178c8a504762272119c4771199029617894b080b71254277405580aa160ca388055068a02fc05a80a500b60e041f083db046645942954233814a02d405f805500b608cc1d48d7d16e108ce1588ccb014a02d405f80550afa016c89581a31cba2c845ba8b47166a08cc00a405b8b06410402d806703261626484890b005514ae5b890c1185d0ea61d4858917150ea61d48b270b0e2ca21d4c58f0b2a2e221c0c57d00aa160c05f80a51996030c15889a507021a640cd81a30a56492c48d93551c0a159472e83988703029405f805507522eac4d2857d00aa160c05a92bd051a44ac7048ccb01860ac472e8380875323e4462438184de0ac41288e0d2bae00a429883811d460ea4762457d8186029405f805511fa44ac34a857d0fc2160c0c9904100b6019c182890d1c091f86061912b257a029405f80550d2a23f42be8bab0fc20d447048d0b110629122bec5831c12066c0d089a520c214ac2be8b1720ce0e2420e890d0c3238141ef8df107311f8602a80bf014a44ac66580c30fc221e433c8b790b2e0684591487996ce2d3c5c581a303d22cf202ac2b100aa1a5443c87710d7921e602a88fd068a02fc0528879013a030c47f49138c124daa47fca3f08ee28ea47ec77306f921e605280bf170621e439e837c90f3029495e8351068a02fc7048ccb16ce44ac43c8a4503922c6a3f0c6770d062dea02ac2b10fc20d1405f80a5257a0a347048ccb0186065c07c805521b2383202ac05500ba28e243cca451656018405047e1868a02fc052912b1c12332c3f0853510f2244c47e837d0bea1cf447f8b130bc636646ff4b139682182450886538bba194c32348ff96d207a459f48fd999644ac05280bf1c121f8443c81f90fc2332c05280bf1c1244ac43c8913056208ec58f8a2f00c203e243cc535002a23f447f8b3f16822cc45968b3d0e7e323c43c94ae91ff17d400a81fd0dad) (ReplayFast.packedGroup 6 0x1d744fc43a9919a1d44468421387da0f6c1c6838700460f8c1098c790752336462d8c5319f233ec7128dab1f1e17e48b68f7d1a023dca629c3a918b6314c6888cd898a7314c1f68c7918ab0f6c9184c538752084c6298d6d005e395462d8e5918ee31d41c48cd918f20fb41ed838b07c617dc2fc853528261b2c9a692371cb5314e62d8c7907da0f6c6298d4b1a9a3fbc7518e8c98a70ea4022803119b231e41f683db1a2617dc2fc8535072a200c3d0879527724094a548c5518a6386a689c3a9008a316c66c92791bad34467e986a31bad31be0aa92ca98b733641d48213070e31bc7128d6d005e465402281fd18f200a4a4f8c5a98df01141048c6e99b3084c1c383891c663d9c6f78cd927ee011266cc389070e3d9c1098e330062344c6888c7907da0f6c1c6802307c6543470d916d02a23e940968ccf256a33647cd4def808a0e2468982131c6634447468c6f041251dc7db4c6f84260ea463c80a111410ea61c48def042638cc7468045070e3d9c0188d131a2255847db8c6f075155861c48def008a558431a8fb2aac30e246f78c79042638cc746802903c65072a86cc791cb94d9620981eea227114488951818f661f448c04f85858a0422746d4a918b7011463c8c5b02a137be0228e8d1bde31e401381fb12be2284857806308662374065847b250625a2746c38707d60f8c7b984070a2e108440d9015175e472479b8f8502963a349b28f590a4d316e1be8c5aa5e30ad4978545593a211c44e352b791ca11f44e84eb987160e24466847d08e222449ea88be9bdf084c75c94551bdd3ae61098eb91c7e145c1098e3f2a1a2a8275cc2131c9214341f583e3175e393c71f852726c931e675c8213256e3924286956108720e247198c79070e00a41c5801d004e38fc29394550d4623044ed89c91bde35b422781372ad14ade63c814504263ae495b8def071238cca2ace3f239f473c9e752b798f20e341c582131d7231dc63a86f707d60f6c26184f5071238cc95b814b154238fa75cd56118f207dc1f583db071a0e2c1c48eb91a22344c7cd840d28aa3e9437b893109ea57a2a2ac3891d723e6c0fb95611cee4ee275cc1f72ac24ee43cb9015006231e402292cd239243cc0a592b728aa3ae295bc3eb256d55860229561070e3e3c31d8f72aac3083c63c5559807a3c4a3d1c02d0f45555e2c5858d129d55560de8580aa33232430288d49aaf04b43014c79808a0544109836706fa0274458421387d60f6c013838904263e6c63c8fd31aae0114a8c8081287205441be8367120e048c750811b05864ccaa8cc3db011a0504022821318f23f4c0a8837d06ce081c4ae4d5787b602240458213008a51744588367041a0f4a63ccd571e46546463c80449aaf355c04092ae9aaf01142ae815106fa0d9c6ab551987b6022ca2e8088aa27260c1758996a9fb252c2cb8a0498f331e40a8421384260112a76d4ed05c20b944b654ed92ba0bbc4df54d9a9b225741738982a9b30b8416f8956a99f533c4ad8301134d533e17382eb12d952164dd88e308ea26ba6abc1f912b9084e31d83891aae084c7db4d578c7618bc10994851fe1084e3178d5704c20e1c1c4821302a20df41b388b1135652fc1e4806504222504a62c24112b952fe1f683db0aaa5a4aa58c8a905be22b2a47d475103552161f683e328ea2db26abc3ed07c6355aa3dc80d0f5a21d2301c603208551de2aa83a8a8b71554920545587da0f8ca3a5437870e0e2402594369aaf30d46ab543f870e0e24a1bc3c7116d50061c4838707894ffe1c39524a7ef3ecc4328fb6a7eb26fc4c882df134d4fce4e4846b08f24f7e4e3946911c927864ed89e127bb0e2c1c4847d08e2239c9ea89d8a7a31a442b253cb88722e42119c23311814f0e9d289ed08de23c29d2c46d08f623a29ccc741137d041e007800b2026405408350a9832e00aa714c27f21512da602194d890f713d471a840d16d239043118e471fea107c3958e29007a2a84b0d814b1dfe206c1f7880510f52da65b48e470c4638d25b4cff5175e38a254fca9f05be0bdc5b44f25828a3c929cbc07509262ba295bc027022e0c5408e425784ae4ada9cad2b122394e2625e80c509854dfe06795cd018d387e2aa85611c3e14d471c937f1c8610e41c887fd103e52e29bfc40d060e207440d87fb202a0e5400092eb012254346f45367805e24da9b2d45b26f1041e0a6810684af095c0589412a6a318f4022534d838a418430953498d521a945d65347883e184a91bd23707294cde3b88b7a97f7125ca094bf9a66e29a25fbcbfb17f21d145fb534184323b6299bc59715954cbeb1a8ac097f71d2c3ad8bfa94c74fcc5315329851215fc50a4c278d5e1464613452d871a14b2993d471208e032a4e7c8c50b22273a992c417090a366a358c3bd243109ce2948851102209cc35852c38d961a243b1870e8bc712ec91a45958eaa4b0a29ec5e30cfa1654a53887110d620fc414853d0ca24c9a991c34f220d4c861b082450fa94c5610684f0a6071b4438a530192f61d4c4bc5159a2b200948dc42b183be01c4a3c82b1034900fe03a803f2afd203e9fa880ea5e7109c2274b67856e0d3c5b3829501ba13ca978c34f06fd4ba6a4286e8a5c71f6c12f52c3894a1ba295ec757048a0dc2384c0e50e1146462f69190a53b037c8c95299862a22f2945c2b506f1)))) (q (q (ReplayFast.packedGroup 6 0x149c48a49118436241c10989110eba2462488c21b120e084c48887611229244610d8907178650ac46b84b5121e0fac1ed838b071254f413f90f708de24425e1c21307d60f6c013891d098a1d4c48c8b632ac925ee48694231dad259601482b92c410dee18f837a8c630d3cb0f431b8bba259210dc213004e0df4318945d06360c8c10d83ed070e0f8c1a783530c324d044be874112f518c6045821307da0e341c383e3071218c41bf8289069e0d4c30c93410b0225f44bb86051db218e47c6463186fa18c4014944292e7138c3f146318116084c1c389730c6218dc7b64973ab023e1a425d42d040630f235dcbc329f9075e1c683870052159413581a481170e1c72d808b03ae084c3218f6c84e30e1c00e83892a3a549210dd18d06fd022e1f683db011615542f9408b81160724648821b2912086c1919025011607242f68e5b0ba6084c1c683e3071216bc1388581266a0d3cad991b7052e1aec4258a090e8a2812425c6850a7e212c3c4825e8d77263c3a2899284e3022c0e485ed01aa086c19183ed07b60e3401183e3004e0d4c36591b706f209e415b916d246a032a10dc1d70d76022c0e48213070e086c1388d131b3e31dc3538c75047618b470d85ed12e6572467a4d9f8d4a086c1c3950d0d76344c10983ed07b631542f94d138436396c1c38ceb19d2386c72e427183ae1aeca62808a8437022c0e4821b04e232460148d9e84e31aec0eb821b12ba396c1c381f91e39086e10d81a307da395410d81d70d76022c72d85d304260e341c485ed136a08ec31689730a7e210c4268861136e400c847421b8116072401490750116072410983ed07b6086c77a8c7483af0fb41ed8d13192217ca0e8c1d704e20742648cd13070e324c648808b0392084c1f683db071a00a401183e322da386c6f781a920da1b2c847d28318ed37be1c38c91192649e2689c3871cb6155476a4c559356169463a46bb9cb6084c1c383610d76315476a8d131bdd3aee2d289d49bdf1aec9fb4d1398ea16943ab89d498ab09140454b39804e032a35dc6bb04262ce41b0838701fa386c3538c769673022c1c38b39048a3aea59cc36b042524ee23689e6843700a42aa81a88117086c04586bb8d121a941f683db071a0e1c1c5802307c6009c496928321b609e48b69584811724ec10d808b0d76396c2e9821307da0f6c1c683891672315480185f70b5e186c0ce875d140a282c4d1898f0a520a6416f8685232931561098c5518ed2ce662a821318ee086c35d838707161a9c36580fd211d24ee62a89410436084c49d930118ed24ee62a821b1282022c109835d26a624ec98089ba92770e1c1c5875b136613744d7846d135a08be3498b388437315435d821329f6315491b821281173154109808b128248c41098c550116250410d86a512760e1c344874d047a254c6488dee843725043ae894e8117315435d82130116086c4b9822f29b6344a117c2130e9a25f435383ed07c6386c141822f0c2e1d742d089788437022c62a821307da0e1c1f194772ac631dc3528e1b0c32324410d8cf4aac70e1c353950d81fa386aa3bc6bb070e51dc9a054fb98ea536e1f683db0b4e17ca9a0c22526814e2e32183d2a6030af4496408b8d76022c2aa938b03c60fb41ed85f32216094c10988490da20a34884868926014e2e1f683db0052084404694db03564e2ca7d408b8d76078c62a83db2a1a084404f808aaa1b078c2aa83ed07b617dc0ce950caac30dac1b78ebaaa1b0e1c04d88b1114a22b4454823d05be3aeaa5fc55527ef0fb472ac3db0be5315635d83ed07d60f6c1c58e55056a3154a5f8379051a0a0c1a9834d27ed52fe62a8e5d841e3972a3bc3ed07b60f8c30b859d0be54fde36d908f0be5315672a82b50d764fdc1bc832307da31529fbc353297e078ca4482132603026c466874511a9395698089531caa084c3a29489129d4c069808e550d4e0d4c1bc8e1b06465852980ce55050209e493cce1b06f9395672a82129fdf11d446d4e5592a21d443a0894f12a621e615c88788d77084c35d8fef1caa0ae415a9039a072254272ac21318ea395491bc94124631d5c4a84fef8d763fbc72d83871daa33a4675821307da0f6c1c6802307c6009c8b68e1b1e3a0da43168f890c261b2c83692352462250415d80caa463009c15b80caa32b14ec425878904b91aee7f786bb0426396c1c38ed519d233ac70d8f1d06d20f8c1ed838d07da008c8b69089232a26ec3168c770eb63e2436589b31d1a1ce491a84dd135a11b44d751959cb60e1c76a821307da0f8cad986170c5a3e2235dce5b070e3b5410983ed07b61aec2fc85f318ea0dfc0cf834f043224ea7f7c38d0712424c2bf827d1fde254410986bb20731d444a74fef8ace396c1c38ed519d233ac1098e1b20723c741b48feea0730e341c486a90afe386c812c27d20713fbe1c68389136e424c4a04feb89ba1182751ca0b0b22280a746c3ed071a0f8c1c493289cb7084c1c3863f0c7a3b3a72ac2bd0d7538963538def8d9644225b2c29916c936ae25289149adb0e1c1c48d4b80ca0f222b4c3870712337c2b48cf69a274c044b94d1192f21d444bd4cfb8eb626ea35dc3ed07b6422435d868b0be533e64e88597128533667f584c698f31b2c63bcc770e9a1d7450b4c7793861d144dd4c7598b626fc3a889ba98b71d743ab8a1298a7) (q (ReplayFast.packedGroup 6 0x13744668899117e23aca1f816d00d62254060846d11751296458823d052e0fac1ed8029003a009c3bf88c107521a3446484bd1176181c2528efc91d71a9c1c3801d004e0e241e283c711d6077403384e309ba03a24edc1bd0b4615fa475c38707121dfc2d583c48b9709fc14781e688f327842e5847b08f227e22e5c8eb0b9623c24ecc9d911d2344c47349d993b2344c23989da93b3279c23c89d89c3738446cfce1b1b3e279c23e89ec9c3723ac478847111d138461f5838b07c60e2423090f701ca13ba6f8c38b071203942344def8d0219d44c74d9f88ea11cc4fc4d1388de11ac47548918052007401388909a2300a400e80271431224645888c102fa224250cceb9118118863108297137d1c3e14b870f143133d61f683db071a0e1c345819f0bf2159218dcc91063625b2648c5e10bbe281a13ac583052e1cf41c68389118e16b42ee85810bfe191a0eac8cd1e76165c43490cb04ea50dc0ea4275852e1cf41c6838904ea06c40d98c91114a232446a90010bfe4d6a65bd43f0b06227400e804b00da16942cf88c7119219f42ee922903a132461c68389036206cc4529003119125e614b873d13a226644c282eb02c9075615481d492ef181c507485b8c0a25da42bc85b10ae21b48658f3b12f2284450b4c7985ee0b944c049a3854231e43f98c771922268c0eac1d520ee3cea63bc2a118ed3246150827503664af417289a098f321b43e48f3b03aa06cc5054c7786760b9495e46538b060a5c39e838d071240042cc85ff1396194c38e4b3786760b941b8478386921e0a447c287111d23ce1a988f2843713d410d45cb88ee4f72083c121020d150e2e585428d0f1a1c12e4b35966a2cda63ac5971be1300e6018b4698b7010c8504bfd85f62ff261fc74d187d135620784d498ab00c41ca422187f2088261ec689266d139621584e4808f10740234b5d86a656da14bc6dd052d034e01680d293070534761404d805a01324b2c41324352456100960c92130f7c903488f84fe57e243cc3df1c211f9eb0b91748f8f04948cf42238a3a088a316c6a52b15144e098851287530e341c487e6852f084c3a8862d04261c3c43c888f06a60a5c688837f04fa0ad448483a90f8d24261c683890b06555c2bf8a0a875321e41d48212852f21e410982970753012c04f83a8852f21e431682130e1e223c1a9837f055a263c3408389071a400c50582b5207206ccaab829706fa0b745ae47c790f218b4109870f111e0d4c1bf82ad131e0adc47882b520720a5c1be82dd047606c40ea87c70fb60a72447c751142d21e63168879111e259243cc70f13ae21e4316cc550c4224244c18681042626aca00888f0b4a160c2cf8941136a26dc14d81b30bba14a48f9862d2b1924269418c54920f06d4452475f869a0ab418483788e1f084c387875e920711ec47a48f387da0fac146834d12111d7e3a2874114251c3e109870f0ebe1d3c4819283120e264434386c11cea23cc4ea49078e82084a479c88f0b3e23ca481c74113c523ce1098741140e26444a88a0d0536181443092e3109d1d7e3a0874b13f91c3e3109399042518861b0821318ea241c31089d50b4a5002310c9070426281c387874f13c61a0c4ea9401111e160c2cf8951141a0a8412281b30a52073c8f986210f891d3e0138b63198e23cc25bc387071612dc4814259862a442a10dca011879022e10d808b04b2047c01380cd16c6031a387c7570ec227f210dd2830117084c10d8c7501161c3c10d821304a21a547128c768e1f096408f821b0426009c1c480cd018e4eec38784b50eba26bc23889b28e1f096408f8027019a1c3634983870716113a045c259023e086c10980271376316c04584b5019a084c10d870d13750c4e34a86d106261c3a386c38704d25582045c38707163a14045821304b2086c4dd8c5b023e009c63b909726bd09663a782130eba1d7c3a7870d04b2084c48a84b918b71d844fc49158ebe245262acc7504252f0e1c68387196d1d7e5e1874f0e1a096404582130ebe12e49618a018ec21d34500475f8e9e1d7c1094bc38e9e084c5e1875f8eae1d7a48ac9150425314e3b08c5297871a94386838d07161bdc13c892c92bb11ec471474f84b200a43a7895d17860cac19681aa92bb25745e1c21b0e9e084c63a8c5525062f0a62ac02928f9257638682590436022c10984b913661d2c3ad89c3258626ea3a7c70d04b2086c04582130e9e257425c86910e1e26cc3658c3d8e96270a3a7c2590e9e0cb44aec21b0116084c1c38c551f151d3e12c870d0436022c4ae8147070e25ea386c2590436022c10980290e9e30f44df871306560cb40d281ab0d2242343864c3d84261b7410d8c750dba4a0c10d808b070e3e2c5e1c213005231544d585ab03511d3e483874e922b086c63a491187160e247f549078eae084a3a7c2590436022c10980290e9e241c389832b065a06ac348870d98f21c32483c74f18b6084a3a7c74f0ebd1886426862110c1240e346844e8ebf022c1c683870ebe1a2c75d85648ebf00a494181a9111e27523a7c25901161c4c195832d00521a240d5838d070e15942d394f884b3086c0458213120e24443af891904b21d643a7891d123e1a24365870c84b31d7c48c82592506240a12cc915004e0964063875f1232086c483821328561d5c48e475f9222086c48382130ebe) (ReplayFast.packedGroup 6 0x133a0eac271042608cc0ea88b105921d7446684bb8d12389413c9466894b0e341c489da859309c4109823311621d3446a427184e207541f6838d07160f8c39e876f0eca286416485670c2612ec15284a504a21a542d387bf11aa54641a0864d06e232e433886c30da21c74456888905c221b445086cf18a51efe2b3955703421cba326c7ef21961fcc4368a19068212ec15282c90e7a1a7432686050e39169e2528a1904661efa252c27103aa1d9446a84bb0592159c50c827103aa1d9439e83410b4e224459a86c9115254642c584a48b4f12ec164873d0b4e22a43ee888910da162c98447dd94320d0425d82a50592159c13881d50eca1cf4a8c88ad0b161c74984907d0ca221a4179884d114215b430d89068b4f286425d873d11520b7c42a87f30fba51aa25dc27103aa1dbc46642c984e207543b782c911990c3e12886950ce10b2618782c9119212ec2d38a1904e207543b2873d11aa22a444e834126122bb443882f329621f2c450861b18ea22922d3c4bb0b4e1aa450c827103aa1d9439e83ed071a0e2c1f188eb0b3a186455786f1112a22a446388a105e649d244aca1903aa186ca5880148b4f286413881d50eca1cf41198e5d112223ac59a88d5115217fc19d85a68f7f39740ce8890897709c40ea876514321aa434a838d0716094433886d114021b0c39e8389097621a486588d512261c743df88a48df7031406188d6897707543548695071a0e2c12886710dde2864152873d070e1a7433c8bb511750b2613881d50eca0b22187c27103aa1d942c182c986f22322138c23311620b240ea8029003a009c460830f04261bfc16481d5112a12ec45d838d0716084c37d86ef1d7222a413882df115a094c33886ab0d4a2d7445f427183aa0b2437786fb0e0609c244ac2c903aa0fac1ed8895097e1a4c46182130e061bbc37f8eb911520bd4138c2710dae535c5574ebb85e6256a75cc1d505921bbc37d838d0716094433886ab0d4a367c1f583db017e407a6f8c6cb0d12492267dce110e1a2762629c1a3118d25c61c6838912261c744b885ff0c0a40044c64c4585be21541e986d70fde188ca0b4b3583aa22b430d8c44935326a4170896e94030d0419d89a89277314c67d89b291870c3c461421b843628044d948918486228223bc47913c251a423b893a859308cc1648890943308cc45846cf8cee161c34e430f84661d8445842718052009c00e88c103aa0fac1c6838b07c6389433888d521be09c43c242c983aa00a400e8027118251a438688bf08d622ea119c1d5046622ec34986cf112a0f6c044838d070e0e2c164830f14322cd41bf828d0ce21bdc5da4b3586460c7c15a94f894330754014801d004e2862187c6cf004e0fac0ea830f02360f6c044827905060dfc3818b3485930e341c5837d1be20a04338827905910a06140828d06ed37c61f580270da21bbc08d8ddc845f0e1c1c5822e916f1a4c71246cf83aa08cc1c3838b11761a4c25d844e899f0e341c58e8d0d761aa41bc869120ad0de61c683891cea15ea119c8b703aa0e34014838b003a009c1198213099e1a9c36583530d9e23041bc875b0ce21a2446646cf83aa133c36788bf06a608cc36586a7116e0e341c583790ce21a245aec46d11990de60ea8279155e09041bc83231141133e119821303aa23543a29489119908ce0ea8029003a009c3b98771046509c613884ce916f0754014801d004e22746f88b5d11aa22dc50cc7730ee2286245bc1d504261d14466905d0b5622da6f8c89d07da0e341f183892122185c84985a3116d25de3048976996f07fc00a48d185220a1473e486190c23bbc7e68fca90c348449008f0885930a0c1bb42718992132c6f888be83ab09c40ea4275909a1814430427184e251c41648275196e23420eac2c903a93a8e1c3838b0d36113a44cc5dd13c50bc61f683db0be6068c2fc42c984ea227413882751cba0bc4120834f24d62282138c8d1052e1cf444c82710b06233445481651d4609d472e82f1069e22a446883ed07c60b7417588ad22160b22751c89903ab09d444e81d511a1075e19081d684e309d413841d787da0f6c2fc81d69d1b555c4a68597141531e663c93f4913309d444c8e8d0d16007403680690b4a2ec2746c89927fe169445b4e858bba254244cc275005206a2267c4cf113139d61f68023003a0f8c0138389038a46a43094e5d913a09144584e5ba1261cba72ac58b12d1344e1c6838b04a25a0a63ccc792a25344635286a70ef109d613a81e3287d09d613a81b904523a341164cf5940a23b423a89e88e5f3a8c394c5850b1628122d3c6c9094b5754984427587c60fb413a861911d6234446a88a511921d04508888910a221b4a5088c706b223342c59309034222a21acc5a719e909d61ac83530c421cbc252876911a209d445844a58d4e0d64141838d07160d4c31087290ce21cb446884a511490d66468829706b21db43b58d1091d70e341c4955486b3234414b83ed005200741f180271162229411e88eb04ea0ea43b48617119223043038ef30a0e3c1213ac8a5047a0cf414b873d07da0e341f18389119a19d415283590c2e06f42bf85830b46167434e93a704e90d661528675052e1cf41ac88ad05ca1fd41b888c70fe6321443688c90b161a72475c8b1047a2abc14b86a7071a0e2c00e872b0e4e19c4252876909c6))) (q (ReplayFast.packedGroup 6 0x2664829868f03510ede4e589430b2614a40d991f286f708cc4ea85dd06e20bf402a8275139226ac3b082130efe57bc1d489cd0b0a0e341c583891de23c2477286b30ce23cfc3938f0286e308cc17e805504ea27244d5876104261dfcaf7838d0716091411e894312ea0d7489487250ce21a349f989c485fb015413a89c913561d84109877f13aa0f6c1f68aaf048a250c1ac89cb0be61774691423385fa01544d5827513921d84109876313a257bc1c6838b1c4a39f437886950466261429e930910e641ac16f8d7710a90bf613a89c900aa26ac3b082130ec627441288253155e26144cc824505be250c25d816480ab09d44e4805506e20d4c3b3864d05f90dc64eb805504ea27243a582130ee227441db83710506441c23e88e486e301544eb827513921d2c109877113a20fb41f1837106f625d430c8609047608dc4a1895f097623ac0ce89cd130a06d49848869109a432c2b6865112250dee02a827513921d2c10983b70ee20dea1dbc1d507b60c94191808d01390dc602a89d704ea27241b883b7071a0e242ff8605200227321dbc74b04261dc41f6838d07160f8c1bd86f1186a32e21bdd323256d0dc602a89d704ea27243a582130ee20f8c1f6838d071625d430c860919723bcc73e86f11e1e48041b881c911d616b429a83b703c636321b8c3890fce0d1613e834485fb1d9c71282130d121d6c4e8405593aa0a5c1b8876b04ea272495b82fd13aa0a5c1b8876b13a20d4c06e837b00aa33e468589848a7b442c4cc42fd93aa0a5c1b8876b04ea0bf21bdd2ed03a90dc613a83eb07c6384427489c706e227344eb89c909960fb41f186130c0a145c7e3437193ae272470889c709960fac1f184e913aa0fb41ed82fd06f216644e585f30bba145c7e242fda8aa272217ace1128a909d613a82fd13a20dec17a82a505560a7c4d588e5130a030c02a89c501ba11b44e342f593a2275c3a2821309760bd44d58773056a275433a86c50d3a21a443590cb105228444ba834f06ee0b7437285e112be49ac185897885eb27444eb8745042612ec1c6838b06c21de432e886910d621cc42687db20d60dc416e853d1332094c36882f5130a1a54338828d10910bd629e89990da20b744eb83ed005200741f1802705ea0bcc2c4895f0972186c8c8861912ea272c475860b139914f616f82e1130a06744af437186821d141b8824312be0674a45898489770e341c485830b16424c4e6437b84ea0bf44e8837b0eda26ac0ea83ed071a0f8c1c4853d00c212ec8499041139a06e42c5861712ea08f43038f0a897709d429e82fd13a20dec3b689ab0eca275439e84bb0aaa09d417e89d106f61d944ea876d135619d4152873d0b061a7443587db09761ab4414887110ba075403083890b6a257c17d82430dd23b943258d8b18be52f2356c5e112be16d60d19359130912ee4e88675054a160c34e887110ba12ea29ec2fd13a209d41bd876d13560a943b289d50cea1cf429e89c50b6a160c34e887110ba1ab425dc9cb0bba12ea356c2fd13a209d41bd876513aa19d43b689ab054a1cf42c1869d10e641ac1c6838b0d2e414c4cc8b370486257c0d189788b6b275433a83ed07b60e341c38389212627342c5869d10e220fc2da89cb208a067c2fc45b587120e3484989cd0bba3ff229ec8e508f6274225dc38d0712160c2d6900311d625d42ff823d0c8d0dee109875d13560ad483442fd85fa275c3b482970976275217ec275057a0bf44ea876f12590bf613a83a9139a181436e82970e820d643ba89cb1356177433e834126b6221c4138ffc84eb250c13a89d106f6275414b873d0eea1da44d589d7054209141a082fd06f22734302858d03662ddc9ad42fd84ea27441bd89d5052e1dd44d5876913ae0d043628943048a0a8439e82fd257a1fbc8658a110e3a25d4302865313990bf64a1837b13aa09d44e882970eea26ac3b489d70d8a0d0429e89850b06091439e84f503aa0fb4014801d07c6009c1c482fb05fa0bc44af8589034602044e585b10bba194c30c89750c121e0c72b95db1f6914f6150868105ee417c95e437b84ea2744013942b0ede1d3cb0280ca84eb250c01486ad0b6a16dc4e5853d13aa09d4109875d0e8a26ac4eb835306f606a213ac73d0eca529c4eb837910d209d44e6453d9396165c1f683db0dba0a5c3a88f3b0bba17cc439906b0d9e1db44d586eb0a7a31dc4c2895f13320c4488546cf93ae0de473a89cd0c0a3fb22dac5b504260a5c3ae874513aa26ac4eb869106a63894326c27906fd16d64a186ad0e7a19344d587730eda27544eb86751e761b14434886b219620a450885b512e91a1e1a584d1290516d61a781d513aa00a400e80270d0e1b942e985e1013a257c04085b50b121a5c9ae89c48b6b0e341c385650b6a08a42ba822c8d0f075400e82dd220e01bc04f464d8e7a250c1548597071a0e2c1228aaf0c9a2754348876513ae0d0432e887320d60dc43678e7d0ce21bbc16e86910d0e26140d1930312be0b844cc46cf87da0f8c3548c352c2e352430289cc8d0f0b7434882df05e626644af85ed2605197634e8679045e2712326c36105521ab41c6838b0dba3cec688877910d621cc3ed906b18ee266436a90531a261a5c4c289c505ee1a1a2d3c2e100290b261c3838b0d2e2cea138c46d08f64f7a119c583071a0e2432e86911cb6) (q (ReplayFast.packedGroup 6 0x68c1194309852e1cf43a081d4814b0c3c02a838b07120a7475182970a3a11841c381d5078e01943a780a503a73fbc4a340a58cea0c3c5bc805507160e2414e8ea3052e1474230876d0e7a128434d825104260e1c0ea83c5078e012c03285830e9e0aa479d886910e221ac86587cb10521c542cd81d308ea1bec47b80a50d0e238446c830922b9074e4f581b303a50a76109830f16f201541c3838903aa0f1c032874f0f6a0a5c6f7873d0eda0a744c988df127a263c3628bc508ea21a44c490cb1e3e25c41a58924853b084c1878b7900aa1ed414b876d10aa0a5c39e8def0e9e224450b88f10d8a0a743c488810dca1b9c2ee84a104ea2812448c2970e7a0e1c1c483c50b06059242ac213061e2de402a838707120f143da82970e7a37bc2c183030602215414f93d690ab075448c968f12d11ed61c38389078a160c3a78b790716284c47a899108ea27bc48890f70e1e09fc145873d02ca0b741bb47418d0e24cc0b0809d24d6513a38ac5b5055a0fb41f580d522121b6c18483768c8f27bc509847511e911e644c89dc868b1774476430f861e0d14109868f0c8e11e414b468f8e9e0152187c34504261dac15c8353061d191e44e8a1288f31db423c44ab8372185a253c4ab13c6247425389fc895712ac6d5890e868b0e1c1c48055078a1a3c0ea82130e1e1dd402a874f112a02741a2864701022242323c74f0e1e1dd4450434580aa1d3c1a2834f0b2b009c06587b522350d16109870f0d1e1dd402a81d5013e019404e88950b061cf41a2808111f6247c48e89010e2a191a1a2c2130d1e01540ea8741013e019404e874f068a14843da8595005221521a2c3db011a1c3c1f683e30c32348c3a78775071a0e2c1c4851d028e04f48ae846105020d1436b85810fe622942ac88f2914b009c00e80e92096574ca6788df130e11bc4c448a1846622742f0896108f6237244ec90313c5215ea1a94b88c8f215c3048646912b01543a78027023e03222cac28b06a216523a0c21300aa1d3c1f683db004e17cc2fc85510b6a49ac065468f80aa07543a0868e9123246446b847b121d1a3e34784788fe309fc89a468f8426009c34780ca8e5f16942f9468f8d4a0fb41f582510d1e442436d83090e5d1ed601387b48e5f0ae4013957b01961a3c47983768dd30e341c4872f21261aea23bc38b071211dc4f0847913f211ac9ea89ec89730e341c393d088d326cc12289488473169402a421b80ca079a109c6e9047211a425c821b042512e611c86e900aa07543b0806309721bfc67d44b980aa1ba411c8469095207543b080650d122174abe87f10dde12e242ec38d070e16942b246d184a61b443f8446988d2133e0ea805500ca027a234c4cf064a075411c86e900aa00a41be8771013a027c040846910ab0ddc15681a48fbb35ec2458dc488d3075403184a907d60e2c1f1838905160d4427784691b3d1c5647d823b120118b613c8376899f015401384cf0e9e18b435280c705fa1bbc941462d847201543a786e91c35133e02a81d5070e0e2437582390dd233ea25cc06319f508e602a80270e9e08bc06481d50472020404e81d48473009c11c80550e9e08bc06442398fba01543a780c5290e1dcc3b78855290e1dbc3b9873d0fba1a5406284b903aa0cac02a874f0dd20e1c1c58389099e18b4981871514021b0c1e283c70a42160c02580650992217487b828b051e08a411c801513521c7c444886d0f9207444a78945054a10f434e485d8992160c014873d018a0cac12881a71d7a08b442e8239848608e242eca01002a26a438f88890f9207444a793a51289133e12883ed07b639f42fb85550342133c668836719611f763ee84b900aa1d3c013870d019521564d6895d13751fce0ea838707120f141e380650b5d1fc6352868922111fbe191837c8fcf53644cb8ebb13011f7602a87bf804e1e0e3a780c68dd301541c383890dd222dc143827921661d3ca33866f096a367a3b0c38924f91d3e0ea8741870e0e2437546e980aa07541c383890dd21bae03183c68dd31a9c36582fd16711b3ea0080548d5b0fac1f1872709d11a2e4a48947099a248232ec5550a8519463408b650c9b4ea4372464ba2fe0f4a305cbc329f1181e162895a8b6b0a0c479459587d60e2c1f183892b8508ce1198a128b1304dc0b0453d851a0dfa254c93b0efa084a1dbc29b24450dee1f583e31c2213a21b8c5b711d616b219ece8512950c3e1bf862085fb0e341c5830e84eb0e1c1c595ae846717844b442318cea0a94660869c82fb1a44712405580aa26ac13a89c907da0f8c3b0821304661df40be8245047a250c4ba83a90c2608c40ba892882fb09d44e4805513561d8410982330ef61df434489d7068257bc1c6838b155e39f437886710d861b444cc8c45130a00a400e802702f605f42c480bf11c908ce02a8275139226ac3b082132bde0fb41ed838d00520e2c00e8027046627543bf82fd06e20cf42e985f306b21a2c4a190530ce20a844cc86c305ca2cdc3f888290dca16543748681138a12a44c280c50b110cf61b8805504ea27244d58761042608cc3bf89d5071a0e1c1c5833d06b21a2c2b2894320a6160c2cc82a11332273459b81b328da1fca19ec3710466015413a89c913561d84109877f13aa0e34014838b0712272c2ee867d06f6250c15083b7139a400c4ba833d0fea) (ReplayFast.packedGroup 6 0x1da419f86cf07da074c1f1827311ca23d447b88ed11ce167c362867f086e184c12488ee84e7084c0528621074a1da427a833f05420cf4367858307b60fb40e985f30e7a0f8c1c4827313c618b44d689e50d8a0d0402a859f0c26277c302864915423ed2139c46f04e50cfe150838912420cfc42989470696251402a874f08de236a1a5c0a5074a0cfc4a0868f096e236c0bb88fa867f084c4a881d3129619f41508921014a250419e86cf0c420e9435983db07da17cc39e83eb071a0e1c1c580550ef6167c8298687129a24fc4a386a10a52092c36382e50dae52bc43f88110846251485a844e85430cf43678213014a18841d286b307b60fb40e985f31a220fac1c683870716008c1f18389029610f41a5877b20a6191c230833f0542254449f868b128a0b946a0844f1d8e1b5a19fc33f069602944d9868f08e6238a150c33f0c8e0d2c21e833d0d9e084c0528621074a1acc1ed83ed03a617cc1f5838707160a8411f862d08d242bc22784cd0986050c72642a185420e3410980a50c421b3c1d286b307160d2c3bd9053067a344439e8aaf22121b0c37386fb05ca1c3c59b867d29191c3e0e9817513e51bee109817513f91b9e0ba899c867f1b3c10980a50c420e941c583890c8e11841c686b306961dec82981d3135e27bc4a389e91336091419f86e585421fd2323c0a5042618841a5877b02961b3c1d286b31a220fac1c583e3071213ac268c72721ee0a1c884434b887a0cf43678213014a18841d286b30b060f6c1f681d30be6344439e838707160e243b480550b3e1d3c3b08d230096442432386c30696134423084c90a3a1c7c2278889128a18b44d689df0f920a8493444d1814a134402a874f135e05c447444d18426029431083a50ed20fac1f1814b08a213cc27a833d0d9e0f6c1f681d30be60e2402a859f0e9e184c32384d11f523fa47e286092696586a323c0a5138605c447b443d8c8e1b94139c213014a18841d2876909ea0cf41ed83ed03a617cc1c58389087209cc230851d1f423ef439b961a84e710f421b8439067a0e94367858303a6084c05286210e7a27bc4f489f10d3e1b1402a86e30b3e21fc4f5860504e51b96219814b067a1b3c10980a50c420e9435983db07da074c2f98d1107d60e341c580270ef612f4829811d087234d475391090e4e053c7ec46478872108c219814b067a1b3c10980a50c420e9435983db07da074c2f98d1107c6191c3b480550b3e1d3c3098d2322121b0c237843d11b623bc47b88ed0493181412488368c8f114419e821307b60fb40e985f307d60f8c1c484bd09d63e8422a8fd8867b1a3c0ea81d304260c6c1c583890d9e029431083a5067a43dc3598d11050e4424230872707c601543b0838701ca43d4227809d010255ba19ec647067a074c05285dd13690cf6323833d0426029431086cf074a1acc0e9838d07161b941a0833b0bba2824829899e867b074c109833c8dcb074c3238345048a1b3c10980a50c420e9435985831a22074c39e83ed070e0e2c1f18389155e442436185dd13d211cc237805513e627741c8859f0ed2113c3fe8a030c26282428e881f0c92211c2104647842602941d289bf11ea27bc239846f13fa278c0bb84b712390e960e98213014a188402a877f0ef21d3c4888cf50c8e177436781d30b5e159c37283a500aa084c05286210efe1de4488874f278648e426343a58d9e1b940e985af0ace015410980a50c421dfc3bc89110e9e13d41ed83ed0be600a400080310df60e9471d8ec5034e3bc480286d6874b101cb0d912507491b9602a8213014a18843bf877912221d3c27a83db07da074c2f983891f2e10349bc881d10361fec80a86fb27860e4c0008093047a3b92323c213014a18843bc80550efe24443a786468b6b3ebc7f38f3f1f9508e67e28baf1f2d074e1c685b50d2e0e2c11c9053070e1b3c2c18213014a18841c480550e9e0f1c2d485a50b36012c3bf89110dca1bec37381d3129d1bee05294848dcf09144d146e58426191a11cc6cf0426029431082390ef118b612289ac8b6b16d40d185b504d20e3410980a50c421b3c02a85a50ef20e2c2da869920a618b41f683db0bf23444689872707121c94423877f12221d3c27a853507a61b5c2108233103a1fec9d283908c5b029410994ed132e269c17d895a8b6b009c02a830f8e9e032a184c0a5042631e214bd4e51d66206a052c213014a0154187802706121e0c1ed83ed04260c3c14b86970be602941848029035611f60ea832127c10a5e109830f014a11f414b85b50eee0d4c35383eb07b60e1c1c58389089e130c0a280c10c5a442439384611b3d16d623e8297014a0c3c10983ed07d60f6c1c3838b0d4a1a343b585b5089e130c0a281390c5a448c884447d814a0c3c109802908fa284c34682b900aa524c35f83090d3716940d4447d842602944fe838b07121a6c4f793d508f91a6e052821308e227f223ec47d11e91a1e1c5838909ce1182184c3eb07b60a7606284c31d450296187821307160e245bc80550e9e0a7475180a5142623d423a89ef1222118428e870e814b0c3c5bc8055053a3a8c25082130d3616d41c3838903aa0f141e380650b060e2c14b876d0a3a11840528a17129e27b41848887111220a442886870c9e19f4502859b141618140d9856c8d0f0a5c3b68a170d8a1cf412887150dc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8cc0e78567014a01540ea8387004e33bc67883711c423e1c1d485af00fe369c03180cb0d2e0b2413a91090426367a03fc56704660e1c02a83711f0e073c1ac811f075216bc6768cf119de1a84052808b00fe3af40268f8c87530e1c1c480551ec602940ea81c900ca369c01b802d111a01fa1d2c1cf00aa022c39e896912ae0dc4984886b0fb650421b8c1cf0e52555c0cf8e5484371ca410d819f2aad0d663df80a486970fb41ed86930d2e17ca18ec38707120f140524233846602940ea838707120c742d48d4a863b555c11980a500aa022c1f6838707c609240dd8c351d7a0c72119c56704650cf634a8e2509510cae0528d6d03a90c7602a83871eda0c2631d8ed485eb00b45e0423980aa022c1c3838b0d2608e422742ef8cde11da119c7f30149073e0fb81cf1e6a08cc64882a983ee00a40d5838700aa3b5c0fc82690dad08ce0e781f71e6a0154045838d070e0e2c1198cef19e21bc4a1086d6846707f40fb80292a5206ac1508201002908c602a808b071a0e1c1c58ceb19d23e1c3788f1d040e3b520e7c1f707da0f6c0e785f9039e08c40e481f700aa022c1c3838b0dda555cb0a855519d6504a0e7c231039207dc0148233283a073a150c1f700aa022c1ed838d070e0e2c378832b19e202341018c6084670a840fb8231039258542b3805501160fb41c6838707160f8c119817d0c26285c3028cf70de23c82119c1c9005208cca0e86d6854307dc1188055070e0b740e78241054208cc76b42a183ee0b740e78231039258542b3805507da0e1c1f1817d0c26285c30282011f19073e0fb8231039253e4b0a830903660154045873d0552073c3e287cd109a21cc34e864f0cf219d42b682a102fa0bbc30289e485df030c1178e1a854307dc02a838713c63a8c240884a839f09040e7423183ee029402a8387067a08c467485a92c2908c605281d5046216a46b6423185420cf44a7834b12a2178417786d700aa0e1c67881f701161cf41ed94f91a261b0c1188941063a02344bd42ef80aa0e1c1a589510bc233c40fb860b014a022c1c6838b06020bbc49e893f0d32414c75e82f512a50d2e0fb8567014a015404583ed071a0e1c1c583e3097216a4b0a817d0c26254c3028cf71f1a1bc41a2c2011e410a8619e81f7014a015404583ed07b60e1c2fc82a10b5233a46758e7c85430fb41ed81f70bf258542b3805501160fb41c383e302fa39f430982a112a50cfe02a808b0e020e1c6618cc51cf90cf60fb83090437160c02a808b07da0f6c1c6838707160f8caab85f90d221c040d0821b186a39d473e876720a61f9c661421b80aa022c4688583014a07542b48e7d04f2086a184c58303ee02940ea83870c1601941e7420b825a082c03e4273825e31ba138c97710b625f2052c0a5138a09cc13842ab80aa0fb41ed838d070e3db47bf8f770aca53942fc82111c3e20740fb8cf284e702944e293f300aa022c39e83ed07c61dd43b4876f1356275c4ea8341055641344a182450612273430986050b1a4d6c445827329310c262cc837885570154045876f13aa1da44eb86c50eea26ac1a083ed07b60e1c1f185f3139617741558f8706120ea44a182450ca625d430c86091f190c264eb805507da0e1c1f189cd0c260bd63028f8c8557160c2c28379139909c613889d084731bbc884421380aa022c1c583e30712118487b80e50e4e43d20e9c34511e9029605286970d1a074a052c0a50556092402a808b07da0e1c1c5838922120bd43938461138e08e492b82131ec611547c04239814a0e341c582f520a6266402a808b0556092488486ef13aa1cf41f583db04721dac1ac87691356250c9c48245130a1a0451042f58556092488482f506f2160c184859904710c26052805501161bbc4ea86c30556128439e89cb042619f4371887f0fda14fa17ac0a513ae0aac02a808b07da0e1c1f189cd0c26181417a925704263e3217ac60500aa022c05282ab04924424377838704720d644a1858d1f1209cc2aa8f8c84e701541c381ba84730aac0528249221208e413942ab80aa0fb41c383e30d521a9c61a89cd13ae0a863028cf684e72744250805501161cf436186ef13aa19d4371887f10da3cec4a184bb0d3a4c2415589850186239211cc0a5049208e425a88b705ea272211cc9d1070e0e342e990450b061a5c052805501161cf44ea82390bc20b244af890b034626141818164849301541c380fc8473015404583eb07b60e341c589d50eee4e24829897883a7029402a838703a608e43748ceb042508e60e980a50b5a1aa4109c05501160e1c4e585dd13aa1a4c37780fd2211074e052805501160fb492b838707160e247b189d1139616447c3837104461184ad58f80814b0154045873d07da0f6c1c3838b0e1a09d42278ea30be61a344ea89d1139626142c8816506060bdc180890b135611f44af4055899e1a3c05282130c4201543bd833d0d9e0e9435983db07da074c2f98d1107160e2469191090e4e11844ec838d0426029431086cf074a1acc1c580550ef6414c19e83db07da074c2f98d1107d60e1c01183e3089e4e2476383090dad0156150833d0d9e084c0528621074a1acc1ed83ed03a617cc1c3838b07c60e2427a8769049210cc227851d00aa167c30988470472108440e881b0ff640549bb839284730e2411c42498d1e084c0528621074a) (ReplayFast.packedGroup 6 0x1fc07e83c5221216942a18f810a3a113c7bc843b13c605f633e89dc80ff00a401380230ce60074052805501160fb41ed83870ef60dec15c8f810e5e1afa014c0230ce60074352838700aa03f488484c9014a022c1ed8389005211541e28f630b4a150a014c023003a02941c3838b0712009c23083c513de169433e89e880470074052805501160fb41ed838707160f8c1c4802700461da41e285a50b3e17cc309807f099211840148f631f1a11544f5860513e100a603f80550116007401183ed0ed20f8c052838707120f142cf861300521154b2d8f6480ff0154045801d00460fb43b483e3014a0e1c1c483c50b3e184c359838b02fa01fc227851d1f06188c7b5407f80fe0074052838707120f142d280270e9e05f40e9846f08f105f602a808b003a008c1f6876907c602941c38389078a167c30983db004e16942f984f51ec63e347b7841112ee4d2c210407f80aa00741f680a5070e0e241e283db004e16942f981cf00530154045801d00460fb43b483e3014a0e1c1c483c50b3e184c35980270d4a0fac1c5802910a6118487b90f5050e0a3c88486db045609c47b28f711ef61cdca5c4029803a02941c38389078a1694013817c8047069c013801d014a015404583ed07b60e1c18e85a50d6617cc0d981d50052075c7c0817d004e008c239846b03a6030c44c807e83af0f6c1f6801d014a0c7401385a50be601541c3838903ae11547b185030045075e02a808b003a0c7435986a5014a16940d981d722121b0c2cf8583004e1cf44f789e713d227ac27b85dd0a521b8c29d87ed10fd075e0d3957c83ab06cc00e86a500aa022c3568249221106ce00e86a500aa022c1c5838908c2134470841a7803a02940ea8387071201942d583ca8053007405280290d3505f64f785dd13d101fe4f9846b13b9009e00e80a500aa022c3b88689004e17f4abe801d014a0154045876f0ec6384435281d5070e0e2411c86eb13b1009e00e86890da21a94052805501162174376833f0bda0bf43f3402393fa17744f9401d814a0fb41ed8387071205f4011801d0be6166c1e2401d8046007402a808b0efe01fc052874f11de282c00e802300aa022c3bc891108ea27aa011c01d02fa01fc19f8023136e009c1288253131a0b7c4d0402780fe008c01389f502fa015404586f907d60e1c1f18e7d1c4a1aac86f8a0f13d6132c673402780fe008c505817d00aa022c1c3822f01fa277c73e86ab08da27aa011c17d00aa022c1c386a901fa39f200ec055011600740be87010dfe1dcc14082751cf900760be83ed07b617e42f98213003a067c746401d834e0f6c1f6817d00aa022c2f982f103660d4c35380a5071a008c00e8027071212942bd91a90e4a0a14884834b03ae0d62109c1a707b60fb40be8055011617cc17881b306a61db435380a507d60e341c3838919d2084c252857b0e4a44241a584bd1eee129c0ebc1d7220e1652109c17d034e0bc41a9807f071a0e2c506898d04260b7417591071342414c1a58594842701fc505805501161cf40be82f1131a4c2443587db053e283433a825c836705f42e9807f014a0154045873d071a0e2c2c185510b36414c5058a0d131a268436382eb1b1d069e052874f02fa0bc40be805501160fb41ed8027167217cc3bb82c9018d05f603f80a5042606cc0be85a9094a259c50185df055105f60d9821300fe029402a83870052069c2cd9615129a259c12082310bc228340be81a5054208cc10d834f2646165464982388437084c0d3961500fe06cc052859b12ce08c42f08a0d00520694505821b0e9e08bc477847b13bd08ce1f683e30c2601541c38271068908c6052805501160e1c1c48cf11ec63af47c69429098d069e1098029034d06ce109805501160e341c383890656182c35d81b3046233aca7c831b0af60de439282fc846301fc10989670dd206cc1188c90842702941c38389078e08cc0fb805503aa0e1c1c482130102096470b8407053a2024a64429d846607541098081071201541c381f704b2385c03f84c684b3047c5ab4213814a075403191e9042608ce03f838900aa0e1c7ad808b07da3b3c2638baf101a3dac3d6896521e63dc210dc25100aa022c19e877e8427084c0d180a50fe61aa403f821b09ea08cc2038cd8846701541c383890c763b3210dc25107d60f6c23b82390539084e02a8387039f3dbc1c3838900aa3d8c04583ed1dae2ebc3178f8112ca3e320d9c055070e1ba47c3407f80aa0e1c2b3823300fe086c1b88f870556073c109896d12d219d410d837100aa0e1c119807f0ace02947b787f300aa0e1c7c38cf104a20294045873d0b523af449c8f8d03662f143178ec08437084c178807e842701fc128856700aa022c1c38213043639f4675855504b23cd2109c07f04a21a547128233039e159c02a83ed070e0f8c1b886131f0e3e3410982ab834609660ce85ae842718144b7407f8466073c02a808b03aa0e341c3838b06b2084c12c8cef19e201fc3788081026a1b5c74490510c0d0966109825900aa022c37f870104ea39f414095ee84eb0e1c1774259814a009c117830e842707541ac83a5010201fc10d80a500aa022c1f683db070e009c2f994bf19d233ac109806301961a5c16491090eee083c76a82590e4a1c9c78e8f891efe54ec74392770555084e1c383890796029203fc359023e)) (q (ReplayFast.packedGroup 6 0x101c8fc848b1036405409a887d1cd1179e21f8407252a179cb4e91f910364054245809f2cc61b322f3d295087e179c94a803d080e47e46ca848b1036052c80a88052036131c10b85670d9a477c2d5952d07ca0fbc885861c8d9b21f473545e7807a49942f386cd1b95179e35185e6887f10fc7ef8401007a49947eb847305fa3a947f1814d09a3146c5504453892e173c1f5443fa52a114a027d4bd103e1e4440d8805103a1fec288803701de00bca048f3d072a013c21f9598896312c4268864e8da32d0cb3344d18c4613442888aa1029600f493280111a861b3e73691e11e091346311851709a116ae09a8ec52a060f7466a44b1896216ac42b803d080e52f440d901510ea3802304c09f2cc515b679f8fd6896315b425886090d363fb2304d2af0c124abc317848b026a39a2304c48b026a3ac2258c4b110ae1822366c5111542052c8f087dc8963215c2aa92af0a22101c1c294bd103a206c258901510fa04d4736456d8ada15a47f2456d8a2e1b34957961b1036405409a862f0ad91b365cb8efc8d771a8c70e46ad841e4fc234ec14126291a6e3178f088d3300bc7ff468f9fca18bc77d45b988020fec7bc44b1a1f24abc08f8f39090e16e425886dd1c251a36149828d02be438a345cf591bd91a1e3d987d1021119fe20f848d21be0ffc039843d0b9e050c8088c8c86f7048c1bd467da9d24e8233cc63b1b1919be1be836b1825194e329909e8aa3141c3d8436b8aa201141b580148ca74a3c1e6464f8c765542324c64907ba5102324c13501524c4c52346478872599a316c1350c4302a46828f028c1708a430a45e7891636540a585e68c1300f42888aa124ca122c0a58fe923c23ad2303c1d309e10dee79b814d06f5114e01e92651fb24f3c40d90151e6e114c8e446058c763be22fec407070a12149969622854f107c14f82a728e9179ea2b8e888b931b8487845b3826a10de05490ef086d114ea028ea681df00dc01784531e7a013c07783948b2b16546ae45ab8ad2391a2bdc5c70af6499440d8e412c360bf428d8e488b53107c23085428b3b50cc3c6459b883e3b4a2ccc62f1bf916560988e6f0dba31222c2cf7b0c5e3b422c0d3cf103615ee01e926528ea107c720456d9e6e39922b4c517286a586a268c03d154249942688fda8acb149c1be8c130aa30d9cb374543883e30d481683ea8a7704c40928d7089a3052c0a691e11d51133e6e3862f1b091336075953689970b2ca5944bb84322a1225cc3d907be523ca5c44b78d521a942d9401d803a42a201fc01d007d12a600e85e6894f007462044a5803a48920e1c01d038511f600e8b5e81cf00740734479803a31ca151c01d054506de00e81b681af007406b4477803a539a239c01d25a111ae00e8a8688d300748b240b7803a02da230c01d0d9910f600e934e837f00740df4437803a39fa211c01d2631104600e902687eb007495143ed803a40221f5c01d07e90f8e00e900e87b700747f9402b803a00aa1e5c01d0786078c037855b073a02dc0c5818d0b0216c21d4c3c30ab6078c1c68d37073a030c96743a58e5614821c6c3c320310e2e10791150bf50e265fa806515010e1e10192f686f732fc3d243798e160dc6203837103ee42bc4988caf086613d4b364371ac7e2074b0d84f52c790d6610793fc869707fc1a2d24f260d0cfe8b887d1177908e60ff8031080e249c31584f50472011219ec5c70df90cae6ee9184801f0864007431d8586485218dc3ff027a02c49a2430f844612fa0acd0ab10f9003e162848902b24a943d287b30fa2003c08642fd8b8e2592085c21910fa1e943d987d10216003e00781ec85e348848fa42ef8db20b62174c48509f212c2169c4390a1220c2164c42f28250aae788915a85531aa4afb42a1878e22ca14fc037202a20149db943d1e790a7627a823885031cac9a64275891a1e2a138c4810892050c78b91d684bb072c61042598e564d1a129c1332335093e11083cc81330264517424d803a4082124c24d049e1e020dec1bd0b3a418211cc6ff07fa58f40fb95e9195e0fbc5ff423382b2105c09492ca846313c40629424845f17249468bde845701d424e84a2843710ac21692ad171d084e34b915683af050c24080730926074a0eac1231229074e00e80a9242a045c877816701b2038c16980c6839f3e4427b8f92838f1d0c3a48ae2838300f420992d300064b320d9c3bf121247c20d3c3fd1a8e4aca0bec2eb05d2291a0bbc15127160052052c01d0382071c015408b975641845d6407f870a12148d640558242493c79b402982421fa2013c58d098d008e17b8650803b009c0118673014a007401485d310ba015404583eb07b60e1c1c5817d089e069c03f80c3018a4e240e9891d0eea05dc4df41a7804619cc052801d0052174c42e817d0636069c352805507da0fac1c383e30cfa1a0436f8a09131609441599109160a1b6c3098a030622181479041a7804619cc052801d0052174c42e805501160fac1ed838707161da43b1817d089e4e2403f867d0d02262a0bec02302fa281c34189e282fb008c33f817c80ff008c5038685132100a602a808b003a01fc3b48029004e008c33986a5014a0fb41ed8387034e33947c091090be61c942d28f831efe18a476941a7804619cc0ea407f8052009c0118673003a1a94052805501160f6c1c3838b0712) (q (ReplayFast.packedGroup 6 0x1d04268803d0f16134401e9265054d1e2600887410e5e1e2431d863700891e666419503271e559a3c5d2651c991e2600884d11cb2146c550814b029a55b23b0ccc92565129e2538c428e83004425084d10b8e1d0470f86fb0af602741b5837d115e11ac5d78dfb0c861d823a0c64109a21d0479f8dfa8e83134404e858300220e84397846b11661d043a4c36b06fa22ba3a0c5c70af615841e247378b8e0ff403a849302723d6405483eb21de059c07180d901be54d400e8469262653ca2bdc20f2c4900462bd83a10022189c3a4457b87420044268857b0f120e84008803d09a215ec932840723f2206c80a88052036131c10b87370c66393239bc56709a240343a0457b8e6e00f4268857a8e6f00f42688407091647e46ca92651036052c80a880520364f04263821708a2159c43e8ddb1bf60cf639b849906791e263198e448e8318cc3a047838e623bfa256c4f909591e0624395ba8ee30e84b3a476d88821cea3a4c4d10e911da605291a88ec3393c2358e488e9f534c56d45158a2a51923a4c6411c011d0631e8e588e6f107c27983ef0c391cbe3fb82750296114485391c88e5318cc6ff4727880e1e94403881d1d951c7e79f8f748e2b04bc737470f9dfa241476c46a1883e503a124d4cb0f2e5162069c02d007a0e143cb9171100a0924a0186a101a51c369a080928dfb1bb43bc46fb8b8e495a377c02d17111bae2e38c7e8dd3222439144b9a972207440f91710f2243941209054861f147418743d587aa12e2373c7350c311b8e0fc81088dbf18ccab946cd85fa0112268c4d10d9a1b3e7ac8143092643bc93b83ff00e6075c76282a310921b3a366c4d1172e1b34130803d24ca473c73386230c6e39b436dc39500891b365cb86cd239e39aa1cac51d0cfd09c61389036821305341628123021109c684f806304e1097631d8641005e325c43e9409072a1e9c34187911012097461946cf89c2130a366d62b09a11aee6238b471afd1a8e2358ed28cf7190c6ec4647991e3b6c6c3462d87f64abc81e82110ac2494c39d839b00ca490a310c6411da1176e31d8fde8b6b122c74445a58c4239aa268c4d10b6a16942ed45fd8c823bea268c077074200442da803d24ca189c95781350c823bdc77e8e6505fa053426880448bcf0504ab8826900c2033a2dac03d0bb616d420391f91b2a122c932881b0296405443e86330c5a1b322edc077074200422dac3a100ee004420391f91036201401e8d9509164994a18814b0c8218f4367804505fa2f6473345a58c8218cc77d4595ab8a4c42140c41f050116063218f8e8a7b107c22985a90e2215bc8f344b98a1210e42ed4453883e114a258c62f1dad10fe6c68d431b8d0ede385820f1e4a58940a283a304d259ac19b8c2b03c214f2077c37d06d62ac2027c09d075100460088581096203bc02794bd1036405443e8dfc8747083c936404f809e52e2110c6a70152493488590532a06109cb0c404f813a206c80a91c90296406c10b84072c4620148de85112782131c2288567036a013c70f81e3009608841d18527053e2b1453582dd04d216945518adb0cf652da027c81b080e46f428890152036201426381b50ace4f04228809d2392052c10b962303c6012c02782210746149c14f8a6b15ae0b7413483b715450e8e30a872b054f18ec6fd429f8a4e0df41b58ab6844337ac25c8e4c809f027480a901b042e171c5c3947514d6107c11d8dfa8023160425880ef080e00f40088d67297a4cc499e92651036052c6f48e4b100a107c24c937308a210fa008c4b101de1604008804f044252e420387991ab508862038581297a206c40293732662052c25880ef0022013c110863b17cd0886203880526e61144153404f880e013c6b485c704421cec10784330b29013e01e8407297a4cc499e92651036052c402937308a2013c6f58e4d083e12648b3404f8b8e0884a3a829f041e0f9420f910b2976379a008c03d0a22101c02780110b6a3564a5e8aa124ca206c0a58d652a66201420f84990746586488945b5807a101ca5e933124ca206c0a5880526e611443518ddf1c3a12e624c841f087f13cc19ec43f2a65013e01e804f1ad2122c93285c71ab2359425c8410809f00f42ff94bd009e499440d8e21067a1aea2c0c4b101de16d46b18b6d0b02391480a96231c82107c80a96231c823cdc6f284991c863eac43d86371c9116062e385808b6b12c40778307007a4994720841f080e206c80a88051e6e47249b98de502961144a99849909e610feb0c910a81df16d421f803d002203bc2df863b0bfa39a478084990a224cfc55040ef84c203bca5c881b202a47240a58407070a207489e84830c765a7401e80110bce206c40293c108a240548e4814b070a101c40e913d090643e42df85fd0a2218ec01e80110db6191c00a46dba3be083463d8e671ea209a40a0841f283645648ff84f281df101c04f80ef07f6156c902943b284a047c2198e6f0dc218ec00a40ef807a004428885ff080e0e14a5e881d1036207c3fd913d202a20143c88799090647240a580ef23be35ba077c0ef0bcf477c72f45b5887e00f493280730c763bdc20f8637008a25941ef8ec505460054732837b84020dea0c4c073026a02a490a91b921de0b0c0209375031200aa21fc5e7087e144436d85b51542122c0a591e11d5d1b6e2f3843f255e) (ReplayFast.packedGroup 6 0xbd601482f506960dc431783798c46362a1b8c6791ba90d2e00882f500524bdc3108d8b0bbe191c62a42f583da00441b886ff06f200a417a92f72952190c3158d8c85eb07b400883710dfe0ff41bc802905ea4bdc0fb94a90c86516c6c442f58f6a07b212ec1fb002107b6008834b070e07b412e8ccd1ef109761a5838703da3b44321871f0b0907b612e801103da32a477d8ca5164107b60088603023e00f40f682f50c423bf40b991610b3a07dc3fd919922f2072493f42f5802207b4301811f007a171c0b981f7248e0bd4a3a81c90f1a1fe4b224387802234041a5c02906963694008802924de36121a5c0290b36350c6bf41ed806e004429a855518aa1fe440188050f421e5467e90e512364152080cd850c86372203ccd850c82370a029d083041500a6029802909a2013a029c07900a60044203838503da047c090820325ee397c18380a9020220720f6c01109a25824821890d00f900a603c8053002207b41c38015060e206c80a83cb2392588c79b812f02960d2c08f802917923bda1e5c053060e20748b891a100210e1e0298011080e4f34105434b999218cc73441ed80f2014c0f682398c663b520f6c053070e004203cc63b00a7014c03c801103da08e48a1834b023e1b3476b803122c24bdc3fd81f72b1e36621a5c23903da450c02980790d1612c21a2c6271e1107b602980790bfe098400883a103da08e41e181e30ab612dc9cf839d07c20f741e5914f259e07dc1348267018603149d190ef2c9e0d1211cc05300f2189c34d41ed80a601e425880530f920042029c6cd00a6078c2aa83a3002a004409686cd00a6078c2aa83a3002a00441a5807880a71b34351801500a6496c03c81ed04720042351c6cd00a6496c03c801106f207b63138ed480a701e400881ed250e014c36686270f89014e0f6873b089a111421983f9250e158403c8261080e189c3178ef919624a5c28480530be507b603c86a30aaa078c1d1801103da1c9c3178ed10f9b04cc00a47278aaa078c1d180110c5e355c00a41ed8aaa078c1d18011080e1a2c3178ed103da0052351c6a300221b3439387c5825e3be2393c62700f11b3631780788d4701e4313868b0d4318bc76a468b8c0600422cdc90500210a9e0ff8f2083db07fc2cd407984c200440f682a700f23c3c345812f1fca450caa9468b84c207b415380790fce3c3a03cc26103da0a9c00880790d1604bc350468b80f209840f682a700221a2c351812d0dad1a8e8a1801119920484351468b80f209840f682a700221344b2382690d16160409780108d471904757407984c207b415387e700f21a8677d91431e123cfc781872f26a101e600880791b32004403e879722e2207439393791e0613d435040798022101c79f94b9103a206c5cd91710f6640540a5807d00f2406c0f48003247a39ac09b85a48d17156c1e181e3259e0274036459ba10601f22c0c6411fbd15b69c781032a050a9e92d82a70e7610cc1fc92870ac200442c0856d1dfa005465c94b90a1204cc40e917121f21114226807d09664a5c0fb92de8adb4a1c153856c8b0315b465c838a8adb004410c81fb0c822a14a5c8fe0854f496c15383f9002215b400a85810266049c7328f3f08e63bda2c0c56d250e160477c8f3f0d9916062e38011246607dc73b807c8adb4a1c442881b0c82190ca5c8fe305fa15b2153c5c707f21584107857b27e217ec00884070dba1cec94394d1054d0e2e39d844d088a4a5c1fc85610715014e36e80528a2b04bc0968f448977171c1079232854f10cc2938715250e158492983a3222a019469985151a7907b62cd868b03da3e3476b8f3f1f021cbc2c041ed8d16166c15382610d4600f42aa81e30022101c25d934103f6494443a87a522e21f4403d800503da0e8c1618f2124ee049c74544bb8aaa0ff40f185c70a9203542f986f30e0a462c338855507fa49040fb87e7023e12ec9bc84f5088612fa25dc4bb00211a2e2cd82a700221f1497b86211e1e36642a480110062098465a92cd0f3239aa2cdc7cd0b363de46a18ed68b371f34153868b1db2171c768855503c600441d18015026607fc03e879722e251d4393859a8d170a9c3e6868a8e3f3df417e871e8fcf4944008468b83c60044203833d0d1607ecb3f8f188f9b00443e287c98c4231c477d47c5854e078c2aa862100224bdc0ff83a300291efe0f183a2867b15541d142a78f7e0cf43df82a70f8a3e2476a80110f923cfc7bf47c987fa11cc6438e868f8b1efc15386410d473b6401e816f24ca1a8a3dfc2a700221efc3e2926f1e111f1615387bf002213443208cb50c06047c01e803104c20e849669265013a39ac78184931eb243bc0ad83c52ad64b823dfc01106f20dc437f92f72952190c65b47b580220dc437f862126a11cde2e383fd08221cda3c5c64126a11c3e09992508c4349bc00842a780220a9c387926f0bfb19047c4433d9dae19047c342a78bfa00441538f772cbe3b52153c621007a499424594b91b2a207440d814b22e24054402901b2782131c10b84510ace0a9c72f833d1da517f600889050f1617f47ef478b802224143c592f703f63be23c5c011007a499448286410d9b18f43668ef68d17420c3dc456983f65802153c7b9002315a4153801109a2145c550814b029a1a2a3c4c70b228d1d061fe8d468897112c97242a78f12)))) (q (q (ReplayFast.packedGroup 6 0x1143208fb285a7418430a4003890e10e428482d3000612ba21dc81d21f212b221ac0310f9d0e9e252829485fb0104057802a85d310ec21a429f841e53d20e5d02f05d1072620f8499266a442ca5d410ba43a3ee2069d6130f2d009e06992952c56009a069c0d3000e31a463381cb021601d424c846b004e15540e488ff026e09a4b0c83a305964a720e4c1cb021601d423581c90a1a0bf404e829e8217034c0038c6718d2378c085838b04d238646598027039231f4243812524ba3582085c0d3000e378c0e58df707a644ec16283a702160722001c82b00065a321d3cdf70b8e0ff421e809d03f2053444988ab113e4a6444b410b83f2042a1c4c12b1bc5072e06980071c6e001c06981591bed03be1f28b750c31034e07780d30712072c2a98077013a0e842e383a70e76158493186fb0af65344292836b06fa2aec55a8471156d0e9e0038baf1ed503be069838901de072c03b809d000e0e841d385c707fa10f439d8561044615ec3a4455380ee02740e580d30712001c32243a787fa171c2088c871d05072e069838900ee072c04e85c707fa0e841c783c5116610f41d387370a1705848d143a78062001c96687371d31072e01880ef01a60e241fe80770b8e02742aa81e30df615ec920836b06fa07dc533823b255103be00380d307120ff42e3816f087a3bb439b93811cc5034e00385c701de360c0b783a71d9e072c1fe843d1dda034c77787371cc64f640908f4c81a7001c07781cb074e034c76743a781de001c0b78d83005a171c1fc81cb087a483c77641cb81de001c6c1802d23ca0722069c3fd000e03bc6c185830aaa49040fb841301a64ee2077c00701de0e9c0e4877124de368a077c3a7039201dc00383a10142142c1c781cb0aa60f2439b8e9b02424ad451c8535028a1bec077450b80ee028401683a703920ff400383a10b8e19141e6909f000e22cc907850a8c8b0ff42e385d30bfe160c2aa85f324ae1c2c1b5837d157222bc29f843d104e149442c8ab70c8a1d6c3a58abb157e24b4310c27b26a5154e00390e924c21e3c0fb82052c7e1c2c1e941cb806e0ff400385c70ba617fc2c18e0507a608140e5450b887a3daa1d3cf4f000e49ec6268c4b0ca6368a178c2f122610e260e48027000e4a1c1d383891d9d0e9e01381c9000e494409985550f7e0f4a0eec1dd25c10726013800703924a5471a41c9800e3bac00383a71b6e00f42098d171a2a009c2e3926f10ea3da43d3855318921e44404940326f646642b38fb9039216bc20f838b1be23bfa1d3c007004e4a1c32341cba77245cc78390af0f2e1e6c0e58683100a1e44ac683a71e8d0bc62308102848f114c2a14027800e091c0138eea848f091c178802707f2001c3108e630252121ca808eed05fa01142858ca3155e1cec1c5843307a607fc9cd4621800e11cc310424785e20fe40138aaf000e328c77782470cce01cc2ae8bed05fa44c4a68850d008a0dac1be85272511199e01380070c432ebc77642f1800e009c76782f1048e0e261c4964107a50e2600381c1025e398cb4390b685e300f420980070aba0f4c09892af026a398c162814d05e1009e00380271f76001c01e841310ea1e9c40492911f720bf43104027804e0e243338247074218b2333c0071a3a347c329d25102660e2c1e94565813e3c8a1c4c027074218b400382470ca6009c92983a1079a091c39d856107f2001c579820f219a53440fd838b074634bc3578388804f001c2b28fbb004e001c2b28f6924de091a2b2c3a1000e199c7b683c5007a49bc12392af0aba047c645850d1f860bf42b24667804e597c12346538e1e0f4a323d26f1ed1166e7069084804f001c2cd90bb07a60d9c013459b8aba166a310c63f1f81180e107826927c916760978cd68b37001c1e9836b004f07e40134585897648d439d4545a0c20e6a268c0ab0152127a267c66707d512de03a81491d5512c644d8245115d10fe0a4840780ea09321a5c76526a5091e0038e391bee001c01e841310ea1e9c40491d51c6e0bf41a54027807a104c43a82470f4e202401343cb878a29e21cdd6910c2d0e1e065967d0b290dc60d4853115f50d2e31f8e3e84bb2c9c2c88b2a849f29b42c88a6e83db07e4775410183f23b3a03cc279050a079cb0a40118512418450a400780222bbc1cd800680532b4c6c64007800e00a42038079084214242674079800e00a440d9015260e10fa003c02900f2001c31d94b91b09001e03c81ed0052004426883a1103a206c8b89015203647240a58007234231b41a540078202152410c8c47155e15b40034101842e0864557825d000f001c6b740798052098412780790a920404a5c8dc4820307b4014873b07f252e46278371020101e601494b900f1093e2688029013600f40f68011080e0e8440e881b22e240548e4814b049d0976b0c938f2a060f742138b01070d093e12e92650796494c107824e87971f749608dca873707b40148770870f47bc1cd43718cba040a1a5c57d02522b5217ac1fb196d097612e807d025a583c32986d684bb098412e886f1b1509760fb85610e760fe4219925b088a0e6c28b829f0a8a17d462786dd0e2907b60088aef007a0bd401480111afe07b46d4902b067e1e920f6c02905ea35fc0f68d9104ba004410c901b0f4a45c487541ed80520bd46bf81ed0022101c65981ef1b4d) (q (ReplayFast.packedGroup 6 0x4b3c1e781139ff6472a07cc149015201d48fb8d51083a08a499a910b0442549c34993ac81b303840a480a900ea47dc050841d0b8e044c94692ad02e2410488380d9035a0f3c07c85f1057e2eac54e8acb156230ec5664171883a171c070814900ea044c94680a923ee094461a8387035605c2128c27903ce55f20d5cbb7259e214a0b8c41d01c20524054807523ee08a499a85c7073605c42e581670e62138c39584e710d2216c1ed4171829208a403a8113083a171c9468c35035a05c4a2e86eb22b905c61608117879e1fa2070c41d0b8e30d46a880e104a209bc0d58a1506be05c408b80a9015602d43388733075d1a0e94d91e31cf204a47a043af808602746ee83af216206741d585f5268613cc3768521122d045e0708251083a171c61a8171008606ac1af8a1504de354408b846d075d154e2a990b71efe20847bb45539c96208472144d99df237f42a98ed4875f37741d7446d8326067401583e10bed0ebe04e9471008601b403483ab01864f120d8cac1158611b45654171835638342e3841d06be2854070826f04a230d46a880a1036202a405580b51bba19c450d8a2b0e6618641a78171146d06c60508251022e37744498a2d145606c400e83af147106c66ee8a410b260cac120814d1cd106ae0708251083a171c61a82f1036213640d545a787120f4a26cc26704a24aec13781932ad6067407a956f0bee0f8405384a510a906ae070825105e202740d542f1883a171c61a8d5107f21cec17885f3088a1394255d4a50c310a6614a83cf008d06c62e3841d01c2094413381af186a354405081ab185a0bc20d7c5cb0956079a0d5c0e104ce094420e85c7186a35442e985ff0356029c05480bd052a377451d81af0af2290452186832c9256320d5c26706ee094495d817d0042065c41b85f50fce0cac94f8ddd146a28dc5c085a682fb101c0158ddd1125038614c85c7083a038414187f50356010c1e9809d036205f403391cb09b202a48a28a3889b3033442585f30bea0f841ed417d87a6171c06783f526fe2ed48a2869305aa28cc0be8a348357107470681aa853310742e38c350532495426c81d903be58e4a3780df8086037a26cd57d035200940c580c723724b5214cc0e1083a0a64abe87f503550a668bd8298835706b496781a903ee56441e7843310a62eac71c90af1ed9038620e80e104f60a2414582610fea20c4021809d036213642fa81ab004a5644063884b00ce316a26cc41d0ba609843fa80e105160a2413d88310086171c04e81b10322101c6ee868500ce472c3e5908109b21cd481a8b0b0c321cf4344834f06aa19465198a35148e28dc54f86c70ca11f2e449802a89b310742e3801f21021cd430c834f06aa13649b0965117ca054226cc52709b21de42f892ac8d0b10742e38a15019e4dfc78d90470d260eac2f983dd03a2148428b8b7f170611d457541d1883a0d7c39a88468363171c1af804b035201a4ac89463176a0b54a598ddd04ba28b45198a4105361a1412f8b510fbe06c43e58a3103a20d3c5c0435f86be0d6c30c483183ce06a40128c0c8feb10742e38c351aa20fe439d8f5705e217cc2228021125613940d481c5208112ae80584aa8f6b1dfc3da801489cb1a4c82b40e184c210742e38c351aa203841fc8f5705e2028461640e184c210742e38c3509ca45ec14c80432ad6037e05380e101ea037c07442998ba6028414c8ddd295a02a406391f720810a665198a41146e1a1414c825f0fbe1f6c41f886b1ffa290c2bc8bb7148a1d7451e44e584c210742e38c35259e06a4012818b2b222ed416a87f529662ccc08d83cf09ca472a3facddd10da1fd4418486d81be0a543fad1b901421fd21c4d5fd071238d2434c5f50bc64f9242ed2b5072238d49858e36822f499c08b485b875e2bf242ccbb510af084c4064855aa4203a2429cf43101921462f5907b08c2213601081a490971a4ca90425d84ba165c2c98b8a908f107430983ab09e520de8fb8831852a4aec07083b51ea20f3a406c3cf0769036e40680db17fa301c1738c0e905354848e5425781521f9c12b8bb501990c0660e8b1f187e1d4460f42fb86020bec6024811a2fa50648814807900e102421088250f86060a403c807030520361b08c0101b5201e3de87c30ff642fc1c88f74900702a466a80cc8ff32a8c53e830105ce2b744248aac8feb0f3c51c47f3abe211a23f4d4f12576472a3f3c0a900ea09bc133926721de4c4c95d84690be91f3e38385fa8f9300d42068c1129c910ee21d94e48f8b00d493247b58c860542199c3c706651e5604f85210a2e2b1216ad10b29020b523c6c3cf23951dc609a94b48ecb419c872475ba4ce4ab23a5ca7314ea0b7c53b42f187f20bc42f94749879e22ca39bc48d0ce211648e5843108820f3a393c64100291c7e01687ea8e2b02842918a6a84e700d4139470f9d9a4a1c77146af9c721abc71f46cd9c723a6c20a8fc28d4705343f0808117291a6e092814d082e13f4345955e8ca71e743e990fb0f2e204c0978155082e194ca8d468b8f7a1eec3d990152739146e28d85071f5910461b3851123123a442088fa702aa507c95893b08cf309f41bb46679dbe122c7304653a5b62c5a323cecd1e2a3a040078f5e8c8b190402245539cd23c0409493e926dd12be5b0829488f711ec56844ada6e2206c00094c688e3) (ReplayFast.packedGroup 6 0x5f61bb91072a09036606d804301b206ac0d0819b013a01a405f80b502f906ae06d80d9008606ac04e825f2836157c6a885c70292107402184e700ea101c0548a29032a094403480c110210b96021855f0ac202ac06584272a4212a41da802100ca069212fc199087d06ae06c856101b61074021825f013a40cc29382e5035617ac83d8461176a007c06641ab8b8e548c40187e7165e06aa172c5c7033e06642f684070fce194212fc0db01b2157c2b08d51083a171c04e937f17620b8c2f685eb04ce1f9c6ee8b2f04be0052171c77f074a1de2133c41d0086139c03a8a290eb5095eaa480ef819a0f3c06380472082069400d882881d3117407440db81b6171c20e8631220e0b8c06c807905e603bc12b81a50036008417240ef81de0b8c2e3841d01b601e417982e10c6230d406c935507c21fcc07782e30b8e107406d807905e60b843189107186a03642b08d5104cd0bb65418a7305d629d2170c0b92a91099e0d280cb003621620bbd10b057d036e04d80ef01b6099c05f80c501b2157c2b086bf0bc5043e1208a6881b7036c1718079021e03ba088c8af0486227a087cd5101b2157c20e85c7186a17ac17040db85c6043c06d935507c2548c07785c702220522087c2e326aa0f84a9180ef083a171c0bb810f0fce4d541f095230b8e044605481110fe9043e1e9811f083a171c61a80d90abe1584a93814906be043c8fb82ed05ee148421987b517620e1a176d09d0dd50b9620e85c7186a157c2b08d510bd612a42d4846109a2215c06542e381de10742e38c3501b2157c2b085351aa207dc2f7885305c31d6c0a4429b9156229c17588ce84bf315c51740ef84be03bc12bc2670b8e1074318837681df036412f81a101de01e412b809b05ca426414d82e105c60be41768aa885c729d41718a7685c328d451782e1146d0b9606c825f034203bc03c8257013610742e387e70536467451a8a3705ca291a14dc3d3002a0a6c5c042ff9bba28d45c08a37148e0b9400a425f81de01e420e85c7186a03642b08d5104be0bcc0d2801b10b25642179ce0d056a06ba12fc0d901de01e404d841d0b8e30d42b0825f0bd60bcca0986ed08c21b2c428947f0f950bce05580cd079e109c45984a884bf03bc04d825f02ee0bfc4258a3705e628ca12fc0ef0136036403c8257083a171c2e9873d0fce2cbc3264257883a171c61a855f0ac23544933825681df026c6a880d90abe10742e38c350bde14d42b081f710a61d6c0cf825f0d022dec077889b1126232c2cb868281df097c06c855f0d0240946a885c70bde14d42b081f710a64ab4123912b01dd1a0612f809b0b8e10746a880d90abe30d42f785350ac207dc429875b0fce17b40d182208ca337743ef425f8136171c20e8d5101b2157c61a85ef0ba614d42b081f710a61d6c3f385ed0346067c39e825e8c9b19441e9801505371904341425f9bba28cc5238a2d146a0a6c340825f05d61b1c326475b80ea1d6a429c26101fa319c7838c4a8d0b1a143ae874d15c9212e53b95eb150520fe5568ab705ca2b72168c2d50daa0b440e2865e906f1d740224831838a427430c47df97021f7c00a474b948228dc5228a33146a164458a42e785ce1d2a3f4c0470fd120863bd877f0e5a449a3fcc5c7186a1be4376926705aa582a3fac41d23ee047488582d50c320b4411447e7a216520482547558eaa30e43ae8c188eab1d5c3aa8751182d1f7e54f8b5316b60b945aa47cba076227c84a87ca87630ec457e41c795ce071c6a98aba8e8f1d1c5df8bba8f9701140fc81508e8b3a847e08b911c7d1c5624b959489cf1aaca8f446d883a30d20e4c52301421c5455b823f14f9045e0e483d2820323142c888ca81c31bf492c877881b310742e38101142a038406c809d08da0eac141835f1aa205240548251022e195c16a95272a660f7429085f30d121be46aa446d883a171c141835f00863544035806d029202cc03a825107b6195c9a182d52a4d040606c804301c2171c08080b9017e11b439942e789ce0b9c9e344e795320bcc554410181b2010c070841d0b8e30d40a480750152101c51491f7102204042734733813a01a2273c14900ea28a40549255083a171c61a8d51176a0b54273410181c203640a48075145210742e38c35015247dc0218407102203042199255023e22f404e806903be55ac211952f02b6148439987270ff2145c3a58101216e140c71b47338aa61ccc1e981f91ddd1c9e39383d28e67154c7b68e392a0e3eea06cc0e10136036406280bf0e7651c42f1468595761d1455f45e3879e4cba128c35f186a493416882d481b3036470681a9004a09440708d51083a045c9e980ca822f05242e3835f186a045c30c835509cf4934a9386932755045e2e3872d22161ccca9385e32755036612880e1083a171c61a8d51022e036413380b9257605241378075249a0074b1743af84fa062c0d781a8849f093c2cb859315c10bde1e9801505e319042a9411784a20bc4070841d0b8e30d406c82672576045c40694f12946139c0e2411784a210742e38c3504ce02e4178807523ee045a128c28504a10afe0e282290c3108860b8817683931e140a88505158906ae3da83d282e32a6c55382e505ee2a6207cc77f0e4a496206cc0e1083a35440a48075015247dc12880d905e208a407c93350392032c11090410cb6))) (q (ReplayFast.packedGroup 6 0xb866a892ad01ce086c213819b1612091421f42c181b2083c06f935483a310742e384a903a1098e10785c72c2a0e1c70580212839090610785c7095217e20e8cd510abe099c134820f034a0cc401082db0db24ab206fc55f083a006402184e70b8e0f841ee85eb219e037c0e88b870a4e1cac0e282410d7e0b8c3188b6701b6427442341d18032037c2f5855f01b210742e382410d7e074431890c306fd074602190cf0bd60f741f0841d09ce083c2e3826303a206841f683310156029ca0982cd2ad5074620e804309ce01b403481d129de117c9f3426388020272120c0d90032010c86785eb080210742739255041e09f413d81df28a6098c12082b70e6509061988337102204dcae340df8a42157c12080190d7e171c20e82c10c620d8402190cf0bd610041ee83e10a6a139c92a837f0eee0b8439280250316066ca09829508ba10c421980df1ea2047c0a582e50a2e21742818f6a85cb201c42e8f691ed620b490b4241858217ac20085350032495406c820f03be514c13182b906ea0adc29185012a6a3fdc8be811f08662ed4441824105e20112120cbf70e8e0ec412084ae858314842af82c101b2006435f85eb083a083c2e3877f08da06840ec82e5066111b62af82c101b2006435f85eb0efe010c8678401083a139c10785c708da09a407a941b06620a543f1948088db006402187328583148400c80d90bd6083c131833104f609f413f8043219e1074273846d058112be42e8ece8583006406c826303be40cc07b82c088db1dec41086d52a6a0b6a21fcc17180a2ea412ac59702c9032e2e38c350bea1c1c5c6401981b20064356843e8033006406c80cb0aca095404d8561083a0f3c1d988b3070e4ab214cc247022222bc41b88ca819710742e38c3501b209542f583dd0ac2032c00c846d0532127c95d880c893f0d7c39a84f2853310742e38c350ac2137422c82990c32504c1aa871488db107400c843f0e5609ec2e382be887f149c065442f943a2a04216c47514f50e9e55a8abb08ea288a17bc2f70eae1d7457142f795761d4455e40cb81b2083c2e380cb0bee036406580190aca095417b831f8abe083c6a8841d0b8e0bcc2fc8247063e213217bc0d9041e032c866801904aa354404d82f6870f12545fd42f78abe171c123842d0222011214fc2b5053d032e06c820f0196095400c90e107ba354420e85c70bea1c1c37a867108b213ac1af82f7035e0e8a17bc019083a438406c82550196083c2fa87071aa21bd4338845907f20bda14cc45f05310c36831903503590bde13193691019072655d82431501032e06c8255003243841fc83dd07c2083c20e85c70abe17ac065863105e60bdc5b084eb09d207243989549282610c41e794f710510bde2e3841d01b20954318855f0032117ca908459079e504c02387150cbe0c3415b85948197100405085eb01b2095400c90e107f20f741f0820f083a171c0658b6109d613a41af873129aa0726131819b074d032e2e38459079e504c38a86d50ef640cc60d80451562090c53c4019819603641078019219a10742e3825505ee17ec37a831f110607240d642f781b20954065820f003243346a8841d0b8e15842af846d0dea0c7c4418c3505e6069430986710036008410d880c846b083c9aa41c9856a0e1a065c0d9041e0064866851f01b2083c00c90cd087e0bdc20e85c7046a11b437a849f2d0210bc21385790aca011413480cb20823f740e4446d81b2083c00c9354846b03641078019219a01142e38e0b004201cc04d88af113e50742cd8234887f03641078d510b8e01d4956846d0936127412a926728261f3a12ac20f04aa09e414281e728390bde06c820f0032171c2fb80d9041e0064866841d0b8e10fc21692ad2d02158410785c70aca0bdc844827b0953533415f42f781361a149a986111c1a0b2426c82f700f110fe2b080d90aba02841e78acd158a1d64558442da8fe27da1d8c63d0aa50bc617887451ee50e96228905a870f38342e581e7201606e430e42f785ee13ec2878eec815b02b453142f79dee141477542e18e4a1cb4a0992bb005602bc21684ae85931f541208a6284af141cabc40ef956e1d3456f407995b6165c535401981b209a41fc820f1aa210742e38c3500321c1c37a85eb074654a49b486710f1a1094586860280330fe41e780d9041e10742e38c3504d2011c03c80190c620bcca0e801b076a03bc8be82b701ba0a52077c41d01b2083c2e383f90bea01e400c82f3283a006c1da855f2a4102b6120823714c9006606c820f0bea011c134841d066203bc2e58bb72082095c00c80ab0159095e1f0841d0b8e0fb4290877f0fc60ec430940ef81b209a4107833101de0f741fc82c90bea011c20e85c705c2507400d83b504ae4db4290877f05cb1f8ca4b861884af157c1fc84012a422d02077c0ef07f2095a077c0d904d20fe410787070bd6527c01280ee84af10742e380d904d2083ca8585f5066e157c17982568593107409b961921de0f3ca8483b31e621fa206cc0d9059240f45ee840100e608443d79355083a010c27392ad08c2039ca09819b05ca10ac03191ca85bf09ec35f42c9a5fa036212fcbe917b60b7c5f141ab9762010c826806881cf107402184e7145200ac16492ac81b7107402184e700de472c0ca80e72ad5036606d809d01b2107402185c70c62) (q (ReplayFast.packedGroup 6 0xf4c7038f271e2a1c7c6c94023959a2a745678ab10d8a1d0c01140f98e4e3caa030cc6519be33fc68180611a0d03a67ca8daf1f3e3e9c9b38f6081b3026c5668acb0ea201e62388f9a80d70f4c7038f270f0a3c54030c031126d00662e3841d003215cc50a806100d60a145f0406b883a15cc8ad86cb0b8e285461a85551aa201ac447872b232616bc9418689259e3224338406b883a171c2b98a1522b630d42aa92851aa24d4c1a58b7d0ece572407c81e12326117485240618032171c2aa929527de0d642f983fd00c2098407e8c6722723452030c0190b8e15542f983e1083a15cc8ad8a15186a3544030888f0e561cc48c985af25064efc96783bb08b247dc35a40618032171c2aa85f307c210742b9839b16c242048fb4019804e00649cb806b24aa01e4385806104c22abc59480fd1902086421a83d280c30064030846b00d601e420e86f30e0a007c246804309ce35443388443236101e600c8061272e01e43fb8275160e1baa03cc01900c211ac039809d119e171c03c947f115e232c3a98675054a01141b584a10ba60b74107857b25d2227c453823f0342226a030c06b00324e5c030828705060a141308aaf14523464640821902d208a4491406180c201ac0218019083a171c03c8d310c620844107809d02f901e603c801880c3006403080d900e603a437f81b481d30364039806100d600649cb841d0b8e03a437d8d310fce157c0cf81a313f6027444b81ab115e05c4465889b114e22ac1a18aec81d300641fe85c70be6157c06c806100324e5c20e85c70d7203a40d187e7137201140a8897f0c0219048a840e980320ff49aa40d9883a01ac02184e700320ff46a885c722da382c248848f282617ca035c01900d611ac039809b01b209e4141828504c22abc625821903ce08a46358d1c81b3036400c806b08d6107400b84e7003e35442e380e9022e419438a87370abe1bec1be411787fa171c18f857a81b30064035846b022e03a48f6801900d611ac039809b01b20e7c3a440d982c60064035846b00e6026c08b80e9083a005c2738021003e4e5c6a885c70e6e1c548258e0d0e92036469c4163803201ac23580730136171c2bd85610e91045e039809b04f20a1455781e7096103a620e801900d611ac00b84e7003e354438286f30e6d01ae00c85c700d603a413c8283195a0dda074c01900d64e5c1fe8d51083a171c074873d0df634c437f8c350c620bcc04f82410abe068c8c5904b06ee2ba415c88cb11360a6c12a88a681d3006403580798b8e32b41be406b80324e5c035828704f20a0c1428c6304c22abc6258d191902058c0f380a11a3a07340a78a4a80d700649cb8d51083a171c03586fb1a621bfc688809f0abe083c0cf81a30fce462c0b8807915d101ae00c83fd1aa210742e380e900d6045c0e8916c822f00649cb80e900d635442e381e91c2602840c9918b05de0e7c29283cf022e09bc0b8419383262ba20f4c06b1aa2157c8c58ae903a301cc0dac09d03270dac45740e9803235442e3857b0e1651442b0855f014203a48c5874915d103a635286a7038e34bc3228d4c81cf220c8a040d980d6084400c8d5123161ae4574809b1196226ca4d88ae80f312c400a406b883a171c61a40619966006620e85c701b2083c00c80790d5a01ac1868061053e086a030c6ad0a4e083ca94841d0086139c6a880610e6a0744073867108b2511a073c20f04d61c1c19883570701018603086ad0a4e0e8c0ef820f2a5214ac20e804309ce0a5422f83b500ce1d3c28c8045074e090c217406180c20e8a035c0d900f21ab410785230a0201ac14f80e707464bc41bf8a91069a29f40f48aac81cf171c06c807900d6027495783251c2501ae06c80790d5a14042918019046a01ac145826300c22b6c074806729a6118c21280e681d3036403c86ad0a02148c00c8263158a0186107806500c2010c2e385f7080242c2035c23501b201e435685010a46006410795290a56107402184e724aa35442e985ff04c655ac1338f2300d60ed403385f50e0e1bd4a668671015e03a44fd84a503264d0c2188433183654d49bf8045023e0bc2035c04301ba01ac1d5822915b22b6c56b8a91036a161c33b958c84cf083ca94841d0086139cab58d5100ca472c22e80ca84c7036403c83a2846b036410780790d5a0c320e8c5c70dea0b3438a40e795b611ec51340df956e1d7456d4079883a006402184e701b2083c06f90cd00f240cc293826303be039c1bf828306a60d441c384ee81cf083c866855f083a010c2738d510b8e07441c38e0b00e6027414c40798032037c06c820f219a10742e3807901ce077c10dc63106fd039e03c841d0b8e18c4073417597462e8439f8b9e81cf036410780192c2a037c866855f00f22dec291841d0086139c92a8e2906fe514c15b8021255a039ca09842b084e217a073c669176a2f5a03cc0d9041e037c86685230032010c03c81a1032a086c11a80e7003e01cc4fd809d1182225c0ba88ae846b1bd416683308437065420e85c7046a1bd4a6684ab01cd07465ee8aaf14520274088407981b2083c06f90cd0a46354400c855f04ce107402184e724aa0b742e39615206614040e882c10dea504c50a82e113ee306c956821b06ba109c1da885f00c61574164807909b10b8620e804309ce5854a099033008a0b844d8824312c5) (ReplayFast.packedGroup 6 0x3e4074806b00c2008caf7877d0e5a55ac1e289cf060a2fc429890930c1e17c401f84ce80d7008c01380191636004403c86f91615018601380191636004403c802300c2171c00d81932ce2026c1e48ab12c863e547b08ee31c5a36bc121817280c338342e58763057a2edc80581b90c29008e03085c700f2006c0c9802700322c6c00887010dfe1b74011806d00d61cec929843303362bec12783710a62016420380c504ba08d40948641071101b601380191636004403c801b004605f42f880610b8e064c38086ff08e637740a4809d04ba2e04771406b804e006458d801100f2006c2e3819300c21c0437f86dd01f203a41e28baa80c3006c01380191636004403c87630df251c435f81a904fa09ec298860a80af08d410d81e902563782011c0270032171c00d8193079a09ba00dc02700322c6c00880790dda008c039903d0036018497e805700da0fb2030c06b1a11006e0118073003201e40138b1b0022158437692fd003601841e2808a80d7326c3208cfe80c3009c00c8b1b002201e437f87010b8e17ac2f68f951dc63e7c7958367082208ec11b8ba48037158400c83c5003201e40138b1b00221bb4352941300e617b437c82df0d4a098c0d286bf00363afa011c019014a06f40d085c700f20a040138b1b002217b42b085350dda1c0437f806100d6413401181d9021e0fa406c872d0c2a0d5404e82e6821f171c1cd40238ac2026c01140a5803215841e2802700322c6c00886dd00f21bfc2b085c7050214d4380806b01d21bb405284b70115029601380191636004436e80790dfe15842e382810a6a1c0403580e90dda0184a0980a50bda1d8c9a683e9021e0a2483081b5174e16345f9410f8bda2c6c131884902d102962e3801900f20a040138b1b002217b42b085350e021bfc1e4809b014a01ac558810f05f209aa074cf951f4e3d847168f9f090a00c427c8133247502961e4809b14f1022e9a4808b175a504c05580a480470f2429a80e9004606f45fc41ab8e22147c3658c1a83471cec219809b227e093c0cdcf9f1f2a10ec7d3419388025a4a0bec5c7248e17dc93f914f07c214ac3b4839a82d306d412f80f881b309e4a09406d8156504a011cacb0b162b22008c5c70046107c008806d0e564502036c5c700da03642f941299c0e39c40948f2681b301b40088023083e00642e385f9041e40942a2406d8032008c20f801107c201b42e386310bea46dc107928b04cd01b61fc83e100da0044011801902fa17bc35387350e62504c0d58279033611f40e8406d81b200641e680110d82008c20f802700da064a06cc0190022008c013854d0ac2157c1e48b7b03460362036c5c705e50046011841f0032171c008872b0ef61de49a681c50c261474a3893ad0be615fc1f08659045e2ec458593c88023009c00c85c7002217cc1fc85f50046107c0b48c3507c201b439a83c503be09040c9cbab032501b62e385f307ba107c00c81c50c260afc2bf828b093e19b487b4011803215841e2855f0a9a05a4011841f0032171c61a934d00221cc4a0981a300da067c13c83e126a9068e2e380730802091a036c023083e00642e38011269a30d40b4809d00da083c0d1910b0441064e7d9823f1dc505a600c83cd02d20064011841f004e171c0c98e130bea067470680d9075e2eda0c9c1690032009c0cf908d26aa100406c41698032009c2e381691c2609ba0b4c55f0a9a008c00c80270b8e05a410885ef0326026c258824682d340cc9aa84010032009c06c40238b8e008c2f983f900320f140b44267a59e4efc0d4876903160e6a0b4c2850b8e099c01185f307b218c461a83e102d2077c107926b220e34ea142c0270032099c10780790b8e008c2f983f901f20f6437d8169078a0a143969684850b084404e85c7186a083c0bb8171033a4b820efc1df0082108a038c28906a60d3c16940238ac20064133820f02d2068c0cf8027042203e4011809d078a01c45668a9d220e0bac1a68aaa8047009c00c82670422083c2b080f90346174c04e817122160f1401141af87e210c20b4c267041e084403c8019004e171c0b4819f1c1a06742f983d905e606bc07c82bd0ef2442c050817082d3099c10881f70b8e0a142f983f900320f24013809b14d22b1c0b485931f2a38b40b98dae850b0064133820f0422009c29a8561034603e41e4809b14d22b3454e816906064ad41358d5f1c5909be04d8ac7156229a42c982451dc506aea0d81aa84cf01e42fa935507c2171c98e8c35003200440be87252826099c137827983be065417e956a84df171c00c9233078a099c2e3931d186a17d400c93550022100404e806d80da0ac4020426b9bea4ad47664267804e006403c85f50a6a34c42e3923301d20f249aa817d08024c74133876b05e602845fc42678b8e48cc00c83c926aa10042fa8535004e02845588a7904863b747668ee10d323602131c2b30156010423441cf8a2e073a12acedd0a0a3b8203cc027003201e2120d063078a40d45d98d3a801f003c6f0407980f2064c11fc63f0c863e5211acdf50f9a3b7a10dc13303d319047c841e79c2e04cc7ae41b5836a00540fd8e0683a30f140e841aba0c206aa0e8d3a300de0ab48a641b583f207fc6fa41ab8b8e0f641cd41939dba1e2c771417d8b8e0f649a641699b423d840e68ecc82c7381c8578f14822f))))) (q (q (q (ReplayFast.packedGroup 6 0x9c00c8b1b01160a2c396846700f21bb4338805724ce02c421893130182031469d4057804e006400892950036078c2aa801f0d5a2c6c06a86b701161cb4145846700f21dbc04e8ddd00ae05240b0896a814b3d6c7ae8e171e2a3d7c0f381cb00f9022e020805a80f35a1400f406b801e381a011c0b104a1007e013801900224a542aa801b03c603542a48b1b003e16dc2d78575004606d40358079011641e405284e50d961cd483688110351029683c841f003200442aa81e30b6e171c15f86850516018c87b849f092e48d483693c88117009c00c8011252a007c01181b500f2027417b40799f4a38cca838f6680d7140428f805f01be306c3aa80630d964d4c0d592350516196c5eb405f9f3638ccb1d8f66804700442aa87bf0035007e00885550036078c94a85c7003e008c6f885f307b24a0c96781a903160e6c2cf805b813a4062011c0110036155401180598d12078c94186bd21b609f413d8d3b0452167c30a400f9c56003c6fa40238022006c0f185550b8e17cc1ec915b057e167c13d802328f25882011c011252a027200fc555041e01641ac401b80224a5400c809b003e006c150846a8037004400f802300320f1c2aa85b703c2107c00d8027252a171c0da806b01960292011c01f083e171c00880230e5607143758c3500364a5404d80270032152458d86b70d660afc035909d00be1bb43b7805b0ce1017e20f80110e56456c2d08555252a4eb4a9390ef00f1008e00d801f0022009c00c92950136107c011808b01b21cc402f82f720da06d48858333014903668ad85a10d09008e00d8011252a026c00c8555004658dc02fc011252a009c00c805f1be207dc885928302e202967038f152a0e3c9a011c01b00224a5404d80270032008c342808b9f3638cc7b38db5295205ca011c01f083e00442e380190aaa0afc13d8023293901c62588044804709ec145841f07ba127c23286bc803f004494a809b004e00642aa85c700e2008c1fe86fb248217cc0fb80a50d0a4d4c1458289009200442a4802700322c6c2aa85c707fa17cc38286f30d4e19c4920808b03221bec9a9828b078e119c2d6860f24e6007c4fb84b5035d02967cd8e331ece36d4022840d277200d4b0840238036004494a80270032045c01180a50197004494a809b0032032c0ce8332819700440ed80270032006c94a81b5013615542e392470736168c53c40af851a08a4154405792aa05245c08a3f04ae3b72011c02300ae01c400d8011004e00642a48555163602940ed86ed0b8e212488582d520a20a2c14680e107d2491c058804907b50296038808b8022155400c963680af009c00c8011252a01c404d80568047009c00c8011252a006c08b8071013615549fe82f700461de48858171033a58da03cc14905fd01c600885550b8e01c40f081db0b420e6c1ec85f32556022a038c0270032004494a809b00361a942a4855516360f1c2d8857500f21a2404586fb0de6462c95592830ce209fc13d93bf08ce4d4c4248229086212d4038833302a1022e03c8689004e006400892950136006c3528549163637c408b808b0dda1dbc33880a5015e0ccc05580cb1d6e499c08d80c52501032e4aa816102922dca057c84905160d5c2338a58814b0f1c3ca8f928117026c28080230a3e03ba03cc0110aaa006401392950136006c2e385f307b20ff408b80790d6e01ac29081cf107d01e604d92830a02008c28f81710fc603ba038c0ef258e09541b487d500db08ec544406b82ee1f9c14582d080bf00442aa92950032009c9fe9241248e0ff46f8915b0b3e06d453c401b8022009c00c85490aaa2c6c2e3820f06b215ec35687070dea4d0c9238c3501960f1c00d80591d9207840ed82690a4e017c197806b23260d7c431406b88b601840608afc80bf0c6402f937f10ce4772030c0af23b5017e16d94970dcd0166941892d03c206b200dc0110aaa1ab42e3857b252a026c01380190036015e011851f0a02037a011cf9b1f4a38cc7b3871f1b69006e00883590aaa1ab410792470046168400d40238b8e0aaa00dc33d0023008c92985c700f2158439d8433004e006458d80110dfe48cc00d87670dba45041f4841f00ae017c02c819a80bf171c00d802700322c6c00880790dfe008c3b39141083e1cec2b0805724c60fa41f2840503265764929843324661dcc38086dd2122019415481df06a22964a9381191f263e745e38e6e80b330f41b8824f017a016400e40578b8e006c01380191636004403c80230ece450420f8561032630f436e81a3056a172c706909120161852011c02700322c6c00880790e021bfc2e380230326015c7b08ee31f3e3cac1138e2c80af009c00c8b1b0022006c61e83c50046171c0c9809d2c85008e0138019078a01e458d801100361d9c61e86ed0e021bfc36e85c7050201c49a683e922f6022c7ca8f611f3e3e9c21c843a8037009c00c8b1b002201e4380801b0046018403585c703261bb437f873d00da0fe439d92532466019402f819d00ae107c2398ddd02920b543a5405788661b740cd819102020f6c12680bb0e4e015c5228591148101b601380190b8e01e400d819300d62c6c00886f90dfe01b420f872b057e4ca404e828b0cda43dc22783c5036101b601380191636004403c86ff0a42009c00c8b1b002201e437f85c70036064c38081b50dba) (ReplayFast.packedGroup 6 0x5a74027415181d200ba095c043078641342d090c9273d03be8ea8f9081d3105c0f7402f81d200bc07795bf1e0504a6890903082370534aa2406580c60194a9f411987da4bd2077c02f01d203bc3208fe6822f10340f7410181f6156c8fe40fb877a15cc20e8c310d6103e601a84b8805f03a407c802f01f604046c3811729c63b4a08bc00723a63b82080c1171e0503ee7818ef704ae103408b8d87013e00d45ac8e672cc63b4c07d8420805f03e4074802f020203bc08d8b9c82030404074402f81f203a4080811901de3e047ec85110236372c0178c9728124cec8b48433099a3ab208dcff52b8104660748101077a18ec3178fe91fea1e52080c007230d03e607480f91e0604046fd4117800e3b847fa95a68203001c77086231e0a3fd422b8d8681f303a40778e4d000e3ea43178fe91fea115c6e540ef8c7603a607480ef01f23dac08b8b9d1dda3f140808f6b01f2045c7768fc51fea3e4ca28887d0f0a1e9410387b30fa251443c281d702123a6208bceed1f8a38dc018820900f61e6c3c88c091f8e045c9f18db881f3046407c8fc682333bb47b58fb90232046c8a58db882373f147fa8f9310fa1e943d388090ff643e47dc8f6b03c63e4c21c850d0f8e131c1c896671d32159c29a83d30b6254d4031957082333dac7e28eed234e38da08bceed1c6e3fd49378f9281df03a48d780ee821f474cb3a40ef81d23f140778fb92d3a043c3c286e11b723ee4776836702620fec2ad9131086614340789472821f5a741fd809f287504063128fc681df3f14776862501dd03e67e286251dd903be7e38e371dda3f140748d1b1a3207bc9b284051f2615cc4d283bd008e0e6a074ceed1f8a18d47e1405f87f23d5c02f882281cf07fc7c240e1827a4aba06fc40901631084036c81b007f4054a70402787825a7a011d50f09123a5a010c0071d99006e59290e4803300c4a7f40118faa4c84036400f8022171c00d8c49003e1cec00c80271636152400786ed0205003e00d800f09760df200dc00f002215542e3801b0f12495c1be401b8022171c00d841f001e4504395837d0e56171c20f86310aaa0a7c1bf401b80224a542aa800f0036008c00c8027036a171caec80df0ece450458d801f0df21524376867100420f94058803e81bf006c00780110aaa008c1be40d9a40255d206ac4870d35032e5528798815f123c18d40ab95e60e2a052c6410dbd022e355821280e3106c447406b8b9e1c52030c3ff0b71017e1cb815280b301d415140578a120f42011c5c7041e1ab437a924701cd006e00780110aaa4a5401380190b8e0d649fe85f303ee0f641ee91411172442c00d81e30b5e15d40108023277e00fe8ae811c8047065c01f8e088037003c2e380110aaa17cc1ec83590c6245ec00d402180ae191a00dc0110032155400783590b8e17cc1ec9141117258da007c0110a92009c00c8b1b0b8e003c39d8c490d26006c22086f30ce2007e14880ae803700442e3800f18921cec3499295250e026c013801909760fe41c785490aaa160c2e98b1b0bfe006c264841f08e614f461a9051118a22bc455853f088a040c19d884309ca1b0c865872311a5006e008800f0e764a54943809b004e00641fc85491636006c32e801f03b602bc081401f804e0064008873b07f2006c32e85490aaa2c6c06a8102803700442e38c49071e15542c185d30bfe1614280851f0d861b2c55b8adf15ae03bc1a0871d0a7e1fb4444400f802215242aa9295004e006458d85c70036078c06a800f07fa1bec2bd85f3036a1c14379918b0ce2007c20f846b245e0b5401081a9250616bc2ba80230e6a016402f90af02c638cc6fa8de106d20b144ca405f8866018488b40599eb63b347b38e17081a08645429406804700442aa801b001e007c23586fb03c600840d49283252a02743428070803f009c00c801100364a5400785c70aaa15ec0da86fb03c603542a48b1b003e16bc02c807524e6183c011405996360ff42f987050de619c48c5857b036a191c03590af0866016439c802280b30a2c2339280804702743428f9b0a36017a00fc0110aaa171c1fe85f30df6016431092aa801f00442aa801b03c603542a49295004e006458d85c7003e1ab40da800f083e1cac37581c5057e4274a4b808b0ef21bf4070809d0df21254011832b2a4e37742f888930a85022e19c86eb083e00442aa86ad01aa152401380191636171c35980a50e2a022c0118670814b1dbc376902d1c05022e00885550d5a4a5404e8ddd029228b45208a37146a2e043728a46801f009c00c801100364a542aa801f0d5a06d40f180d50a922c6c2e3800f0b5e022c392910b0c1e02ac36e86f9014a19c402b80751d6e499c3fc80b107d610c42f8924280af01e40da805700d6541c7c884ff1f3901ae0da806a8157007c00782e28117003c00f85210ef901e620684171f25015e0da806b277224c43cb8f931d1e169c862400f8022155400d81e3003e03542a4802700322c6c2e386b70d66015c2cf800f0e5a1c943b186710be60f641f080790c2d003e00886b30d6e009c00c92950aaa1ab40da81e301aa152458d85c722b618541ec83e507d2491c2f9865d0c361b7433880a500f20a2c1ad846701564a049268433215e003c0b140798452010414780ab037d015e00f80110d661adc2aa801b03c61ab406a8549252a)) (q (ReplayFast.packedGroup 6 0x1f146b485070812577a074c6411ba102860328013004600bc0d180a128a21b5c27f862f03563fd40eb815501d23ad20d5c4ff000e055407481d71d2502860d181e3005e008c0098065000e02741a38e2f082a028474941a3805e008c00980650346514436b84ff0c82055407481d71d5d068e20484ff0c82394420a960112b23abc10284332a061b5a032c63b0027008c017801302aa01940d18e9d28a20f4c0d2c50301d1068e0eb80659c76105474e819f00ca0f4a0cfc493027e06947ac4065806205541028367025a01ec3ce90fb2201004e032809f004640dc01780650706068c0aa8013041217646b08b2d1bc5004e20b8013033d068e0fe802300ca124c7ac81a3027e06968778f532a69068e04f83d322ba44620cfcde3003635d2032c02f00ca008a050c139033d0196032945107a6075c0aa80a10a0603a431a862521ba3a6a074c4170912048c07440a1882e02820b3c1e3199503a6345954481430284009c489002502865d78e8e80cb105c04e8065013a04e420b80a100cb05840aa806503c60d1c525823b012a1e9c40480e923aa389a050c19f0142010c0a8cbeb092643b40a8816700ce0fd20cfcbeb0926078c87681679e6243bc0b381538526482a0a8d1dd21de30ba085d1dd21de55bc0b340658c6a1b32011c037005e008c032810a823325ec872410b9ede3de408587c91b4d042e7b78101800e3d8c077c6411f0e3fd4a244065804600bc0328fbd01de1f146e240ef800e3e843178fe51fea1602057c001205501960178065081212b4a7240798fd6000443a4065804600bc20b84fd02aa01e410c80950f4e1ea440490fb107a507c58b86d708a255c404f814128720f64ab891d51f2e010c03283b480f33c3471d40238c76008a02dc41d2b2d008e03c80370046368c7b48557005d008e0578079005e105c6db803500b6366c8148483063a008a057c02f0706105c24285bf03fa0864906800b264901e601b802f00f201fc7b4407980f202bc31a86251f763fd47df40af805e01fe20b8485015d01e601780791f2200f4855810a80f300bc242807f00f202be0aa8013802646ea03fc02f081e00f403f85d7007a103c8ea807f25262cf202dc63b00b600bc0a98209015e016c01793b90f2e201407791a7015f016c01b802f1c323d6c20781ee80b718ec057804302020f0402d4101805e03a4ac340af805e03a40578d6080a303a470c4037806e0144080819f02a2450c08c415182a200dc0288101033e5a7408c4151833e00bc01b8051020204641e187b70866001c7d081511c5d067e0809675033d0686b3090e4833f0404028802f006e10240038fa11b62512ca724197800e3e8208cc641000e3eba080c101032e01cc1fd94c1077e45ac02180bb09e206640cf80b725e902ee02180bb018204620cbc101261e00bc01b805109fe10243208dd1289610820acc4f11e2e5092080c10125de04048e98196820304049098051006e552c01b80510b0200dc08083bf008600bc0ac921082af00b41394101806e18bc0cb805102ae06840808e56834300dc028802f081206843778dc4834318bc07c81011ba9065e0ab803700a200bc20486411ca21bbc6e84157806e13fc01740d59e663d62028c63b006f00dc017815700a209c40cb83fb1eae153c2b192ef07f601cc6918d271f7a3b141e980d51d3a067609a92670c0d00ae0218429084a316c015405187f636f40288f9726f6202c87d9675033a3ef2028c3fb27f23f2c0e6850301e201443c990fb033a3ef4a2883d32abe4f6c74e419d9d8a465c1e941979f2e07c47de4157806e38ec0178157032e3e5c281845510723a740cdc44907ee1d820cbce3b25de36f4078802d207d055e01b8e3b005e3ef40cb8f9728c236f40ab855b07860e74219815183f605420abc0371f9618a40178e3b1f7a065c7cb840f09fa04bc2428d251a4207ec3dc81510f2e1e7440994cb0fa617142e194df08aa385417484d302ae22249ad41979c763ef409781972426010c1df8fcb0c523f4420e83a52395065e71d8dbd032700fc669417387b25302057c035015d05c6099941504a5054e713803d015f4c9471a4037806e00bc0a981930c6a3f3405784491b7603c41fd8172815f140c68f8d1d02e20fec0399425032e0e7ca28854f07a6462c3d884a3015e3a6a0cbcdbb01e205ce0b98fba82e30f349f584330c6a36ec0b88f948327054c1fd8073006e00bc7e680a100860efc7ab94c123964204827811882fb0fec7ab8bb9033e47aa0bbc1552a55054e01b802f02a6561c31a8dbb239a00fe01f879682d303c44de4153806e561c01b815325de0efc021802f0c6a3f347dd8159883a472c09783a482a700dc01780a18c6a2ebc7ca4037805e054c0508037077a056404f930d0a1505661de93eb01f61484ae584f7013e598c0b1403782a600bcb3a815902d20564207803728f64dea0acc1591b5905c69bd84551016205c0b841739d8a0f4c1b3917682e303c4281847e82d3155c7c84151890a1672050c0a1005e05440b491d31c6905a66348c67077a121427b86251c7a486420e88450ae62694228803321ae184c20b82170e322102050c153005e02842ad96750a42140c56b85df0baa17740b4848502e6302c0b88e2682e735841248dac82e300b49fd41699c6a3e44a308db682c705840aa8a5a82a7) (q (ReplayFast.packedGroup 6 0x83e3118dfe8417126420f85b283ff45c43d99577199d07be2228f5483d718cc71640ff81fe17220f4c3bd200e151c9f583fb00e61ac407d84530115079e24c85b281ff0b1407f41e1801e16d424c933f2661077e73b8cd283b735f48e341d984d2083ca818137039e2ccc5ef926705961c1c19a41d184d205042f39676839f09a44014025841a05041349571293e06b40129494839b04d466a41cb979e2d140408a8880731cf401c41b1826213f40d841bd840a081c71d41b9869a0d44a9941b182aa4e5477441af800e3b7a0b9c3bf0086434cafd8b4f02e506ae87f86d70412381a0cec1fd1b322fba0c9d2a125e603220b1caf50029055e32085da829f190431d8fae8277189c387412b9daa2bfc77c410d8c5e19047d840df82564d8a068c62910c102c631780af8c82394a036c0071c6101463178f64806f189c77c402f843e10642e081fb067e27043d280ae801b00bc009800d1de2006401b8039173a001c9778ee4807300bc009800d003200dc7788ed702aa0e0c9d09265103a206c00481d70f66405473593b1091204340f59516806f3bc42048efb006e362c03691f8806f3bec01b83fb1de2141c0398cb5155e00e47728043077e53047ab84330d2e19840288e6b024a4314032c82b2a850146039819c8073001c77840379de22bc476b4019805e004c0068019006e362c3e28ef0806f3bc46ff80071dca141c20492ef1dae1054735849312b210cc011c13902150066009800d1de237fc01784091df600648a48d8a803300340098dff1df63bc40038ee5005e148400c83bf1de2141c04e8ac480333bc46388ed6801b00640118013005e003401b8b9d25de053a01bc503175e3b749778d83013e03c4902811f027a111c731400d802600bc01b8007001a0144058400d806e00bc242800c806f008c00c8013005e328464e8eeb09fa121401c83d30a4200dc731816102c6049435190c50bc24e1201bc3fb0275008e0118013006e3b44017801901a2075c72f8489001b10249d09265103a003489e4037805e004c00c802301a2019401b8b9d0706102431981d701be3fd41839265103600043118fff1cda1754a8a40df881219f47344037806e02c2068ceeb082e075c731848901a251441e940d19d9e0e0c1eb40b18a0e037a032c06500420e0c204800727423b7c40e81d72b723982032ceeb016212240eb8e62804700bc00980d100462bc40aa86231db208e47fa93311afd008e767914b1b06055420b8439070612140328ef31fea3bbc29c802281a31214058800715e23b32058d32b1db90196598803b8f5a4b6201cc41709fa1214a068039105616ec794403982aa1214a068131105620d480a88131e521f0c90e8039012a135c2de818300764dac1a48364807f18cc6c440238b7e203a00cc013005e008c20480190a0e006c0588d5a8037001caad8df4803300bc011801b002600fc0ab801900ca115c31991d31b1101963198065077a1e52032c0651df1006627f8019236620748b880d11afe410c9ec819f0af9006627f801901bf037c6c24157800e115c6c04065881218cc0ab8d88807f00bc009801b004600fc27f809d00ca4bbc1df965880cb001c27f8065029f001c8a1817080cb055476f8521025e296c2c48a3e807f102404e819300ca064c0a281ab1fea067c0b0803f029e048451541ab847218cc20a819f1cd10196311863300ca06ac7fa8aff1db106ae6388ed48327001c2048ecd0a0e256420a84332a06398200cc4f9003235fc016803504664fb4b018e5e82e318cc771403f8c4639b2011c01b002601140178df700461c0c0b88ecf07ee05bc6518aaf0892051461484a6804700bc009801b0046360c6fb81931dd5008e6fb809d007e05c40118ece82e310540cf8e62807f37dc775812f09fa148451f813702c5008e9778edd0a06115466488391cc5006e009802f0036008c01f8171036206ac3e28d5a8357080c0d791d3035506be1018007081206bc6c041b1881237cc6bf8203035f00b4283892682e30054003817125de37d4b30820a8357102427f8633197a36220d0c6a9077105c60038ecd0c663b547fa81ba807f008c00a8ecf1bee080c0b88d83007e502a0b8c0151bee04b4101807d0f2e40540aa91c925de3b72028cedf006f188c019c63300c9008e019803700a237e46f98023000e37d41de84850812026c8fc881d116a44f2011c007004637d2028c03302e2080c00a8051034236120b8c0370066160c00a800700a23b7c077c62300c900de019954f002a0144ade40339bee080c00a8eeb090a13dc0b8401b802600bc00d8007006e37d428381552672556c6ad401b813a00546fb820302aa5564789801b1dba00cc6c180ef07824062077cdf7025a4afc777405184060142032cef91fea3bf2028c48509f205c201bc2032bb9008e7fa864e802700bc01b8023002601440329451005e00dc011801300a23dbc36b80ef0aa23a22077cf6f000e3d8c03280ef013e4c32032cf6f0a0e38840038f63081225ec31786411f1a3e1c7fa8cbd1b4d01460118065173a18ec0178037002601420d1d1b92bd9019631d8064814302a4aeb80ca80cb00dc0098023005e01947ad8635034606ea032c155082e47243d4883d014201920d1cff51ed9028626a81d71d0501960f78e1880270284011809f206e02840098065005e) (ReplayFast.packedGroup 6 0x18692a800280a301442e9800c80a3000c02180190c76174c04e838d01b100661df80430836434c039900727d6321403780c1016e0664278401781820e62001c019000618ec00b40218e1221e200cc01900420464003800f004200640fa8db2804300840288003000e0064b3a8f6280a3000c00b8007003200840ed8fa0804300840078003002e001c00c81f51eca4a3c0864021801e000c003801904c200840fa8f650e761584108800f000e343c20091d0804300840078003002e001c00c81f51f4638c400780071a1e1cec219850924be1e8405590bf02663cba010c0190006005c003800f00a10066030802103ea37540018da70032005c13081e901d1006603080210006005c6288da704c2190c6eb81f51baa03a42b989a504b20062030c021001e026c01093ef00c1026e00180170c5e19046e94061801e000c00b862f1b510086030802107f601cc0588003002e4fe413081f32422007c05a40218162018400180170042474c20688770f4a45c492f954a8043000c00b809b0162018407d8003002e19040108e5081f70ef49fc83d907661edc1d0826103c2056407d41e1845a03e2058c0b124b6018207cc219151502c697e8003002e01841fc800f27f202c205cca93152e161c54a40b18c5e190405880f91fc10186001801701724bf40f9800301724bf400b840d10ee1e943e887b303ea3e3404f81e100c23de4a1d930d0dae1b8c74441db881a3d2205cc003002e02e4710897b194d02e60018017001e18bc9a08e23006a49c49db402181f2055a001c0030c76008405c8003013e076c183881d22e240dc66d8d6883b7000c31d8021017237140ed80210172371410281b50fb90816001863b004202e46b48c711b89016e8e5805b079d07ce321801283bf124c03a8139015243bc8fb968b237e550414a40b9a5fa008400781f51ad602e40ef8d9d0e1608146e684090a0e00c401090d503e50816007802103ea35ac00181fb0425077e007802103ea35ac0018205277245c440e81df0427000c007802103ea35ac05c8021001e416433d40b9801e00840fa8d6b1b8e04bc05c420f824215f20fac62f000500867a5802083e7003cb1f881d27423734205862b08420a746e741dfa7423732005c493027210da004c2c5029a1a1c3d292eb0016002462c81f283b72bc46e541b5a3c2052c694408381062cfa082c7a50f661f440fa810480af000402b41299e721e9497540b99ad600c402b8dc68007000c5ce8128800700846c280031b16003420681290042005c1c191f91a5220740a590f90ff647841ea8f391add000e0108d850006361c010800f01723632001c0211b0a00840038d81083604a42008017255e3b1402c811f002a000c6b741298042356c0948d8b26fa005a0d0c1550a0e00c48d989311ffe2e6c0fb8535025a470400a4129804204a46c2800f1b1a356c00b8af5002a1c2cae781f72c7e1eaa094c021002e31c46ad40b9852e005a01fc073026a510404383dd03a500de2449382805316fc05c4021a9c6005e01b80211b0a35fc0038d81155e005c01b802900423614557803f0d76362a01fc0372b4900a601b8d7f0042361455780071b0200a400bc00f002e00fc6c54029806e356c6bf80211b0a00a492d8d8a805300a401bc1a1001e00dc76b800d006e06840078ed700423b440948aaf0c6e1b6a0d0c129006e06ec97e8ed6825300dc22b8df2809b188c76c4037809a2e740268021006e003c77d80071dbe2abc0f495bc806f008477e80071dbe01341fd93f9006d0136094804d001e068422b8dfe8343001c0d091af02e10686557801708ae553a00bc3f7108a1ac41de80170d560e6489980fa809b04a400381a1009a06d492d8f0e836b496c1a2404d873e2abc2c191d30ab6326464d8c951bea3b9c772876d1ae601340da90e4834346bc90041298136008409481a1001e084c77d41a1801e3becade80071dbe32ac55781598bfe160c1de86b10ae64fe42ad854908b22b2456385290ad6213c41385410ce619c439890d0825300846fc80071dbe3bf43138ad31df24fbc77d4119800e36c2081c1210b1d035609c80d48127351404940b588a607bc05a40ff8246053497591810f4902f60038e2e81231aac0d04021804202446bf800f1b16311c55780071b02107405e86370c6601146c4872b0ae6269430940bd801a362a048c0211b1a0de40108d7f000e36046c693ef0c4e3622010c09101fe008405e8609001e001c7728b591cc102f604880bc81ff02442068007193232546fa80bd001e3b9401685092972249c40d881f0c66470a05ec00703b63b9a05cc125090e080407f409183be00d420694b9103a206c40f91710f6640543c88091029602f400781031306487405c4103823237ca05ec40d006a52e440d90150e1902e676991e11cbd02d680e91ef089a04a4081401d803a02e405a80bd02b1007600e84690461077e10781df155e08840f4800f043618cc5ac8e688437122c735400d8c6e0032107c1df07f6083c10d42218c12077a107c1df013e0fec9f7848b2882083a10dd3f901b1085e315800c841f39b43138e6883bf026c10781df001e2abc62e8dff0a22085c10d8dfb044237f41de86b1134a47c456284dd21a108860078728843713241094217a67a376a107c4571c02083c700862727de37f2109c6370031)))) (q (q (ReplayFast.packedGroup 6 0x206c3d987d1202a02d402b8874816b0244006800f1e8a1b8c75440b1801a0244007801d0bf902be0528091001a003c05740a581221034006800f014a0844183881d103612043b887b3202a3bf484d8e6c814b00340078e010123029401780030122029403b809d004e00342aa8583000e09843878c7115ea06bc1db8014814b18bc05880a5001a02442aa800303c608440d692af016a003410880070ee2199a05ac0bf02cd02c6317800d2c5602960488007000602740138df48123103400e80a50c4e0244017812a812318bc31380a50122001c20682611dc632c428b8959060e10cc08181df1cd102963178091014a02c4313800d04223be43e387711cd102c63138598814b0034313962b0b31024600e86270d4101e60068261003a000c097812d11f2338c0ec8f1880c3293c5c9405381d601ba026c40d001a003c00e8f0503423b62012c00d001e08b4001809d0432394c1e08a8a801b1034006804d0ad2014a006c061014a014c0f980530c5e01e410694510006078c006800704c2007413480251d8a54fc0e880f501ee506c2ac83d907ba0f7c33182952a422da424f8fb480f3014c0f98091001a1b5c1308003017600340268197036a01e2048c073001a000c029800704c20ffc31781f30c8612340a180b100860f047fa841b01223fc45b4942707d6147422c857110f102c67da83951f6d02960308003001a02f404e802680c30184052805303e6000c058800d0dae098405a80bb816e01e60298517060e206c41290150f86046c03c40b78086106c2738073026a4784054849921de056c0d14079809a1034006805300f23a9a05ac053001a098490883952ba102c60298007029d029600e800328a20196106802529d60742030c053001a552a029c04d001a098465a840d000e3b940308dff18e23bec28b830712b22074219917103be014a030c00d009a001c7728307103a1ecc3e880611df634a4245814b02aa39ac09a85a480c30ffca2884810dae07dc0848e6b03ae106c0054053a7b239aa026c01d001a01340808002809b00740068ed6808f4e1c80884bc803701d4050400d801a045c006937d0006006c0068077013a009c029401b801a0074003937d1d99003600d800c80670ffc2498032803718ec0238061009a145c052801b0162106c03280028163001c69494050ccd006e00d8002814b160c00180ef035d013631d8003003a001c7668ff50099026e10681d080c3026c05280610c7618cc3e38d29280a39a2030c04701360294001955d00c1029602386330c09026e00e86330611022e29c8cba80cb2da40b3840d08a203ac36940618a2e001c00e8003081a47e42458439103a378487c849900a2599c7034051826e073a023c04700a2514431d83ff083e000c00a80611fea18cc183881d0f661f440ea80591cd1018600383ff083e0c1c40e87b30fa2075402c8e6080a7007411c4051800e02c405240478c9e18ec31180071dce03641ff8073091a106c1f5800328a2059c1e08b69284e14bc2e8865708c2447c28e84dd008a0df466e8300806704f4261401d800600cc02183bf0122098402891cb005642c406e809d23d655ac07592ef00a6011c20e90d30aee3fd400e800f0a2e037c0f981572ba2116439a80612a721b5a030c12f06ce44b4a26402b883a434c2bb8043077e472c7fa807307f6401c9f5808b0056114c827945f01b5014e02380330006010c1df809100a23fd400e8261001e07cc320809b1ca1011e001803300860efc028801d001e05bc0238dff013a42c48f592ef1df604bc51c83e3018206541ce404780060074028800f02de00cc20e90d30aee010c1df809123963fd413083fb200e4fac2b1808b086600ac80b845304563bec12b8f031cd6530c0324033803a01440078003000e00cc04e8ee50752053a019c051001e0074001800707f601cc6868ee504c207cc0a7845307864e7c58193ea803b18ec001801d00ee0274030922b23d60aec02183bf00a2472c06e80df25de09840488047052a107486985771fea10340078033001a46d422c87352a7100ce02885ff0006014c01940618c76000c00e8077013a001c1d4817080a718ec0298014803b01440308003083a434c2bb8043077e472c130801d00c202c631d955b0005029631d8df480c3001c00180612d3a18ec0b84061800e000c04e83a900c1007603983fb200e4fac045845301764204827801d018d026e03983fb016901be0a695e280c3014400781eb1c5d0146037800700c20144001809b22864bbc7d8409b80c2001c001805125de5992030c00700c201be92d805080c301bc030965c80df000c8a1805080c3000c977805180c201440378003250e001c0868ee680df0184028838f000e000c317813a80c3014400380611dce18ec7da4061800e0144311862f1dc90146030806f00a2026c0f98f0e8137085c037c05101361a3c0288003083600641df8043076a117c04d806f025e02c4787851100060efc13080430122027491591eb234a103407b80df22d60e7473d83dd018603048778a33148a3ad484580a502ca121c0a6868b283d02c602880030032026c288806f025e000c1df804308360ed422f82610122027491591eb234a03dc8b5839d1cf60f7406090ef147e18bc26f8b231cd501be037809b8006006404e805e80df000c00c80512a99) (q (ReplayFast.packedGroup 6 0x44dc0ed40378c4a00d610285bb006a106401b80d1090251440fb801501b2002406e40d982860ffca28848d23c202a402c931309c200ca068c035006e01142dd816f155e0e3c0028419009a07840f5850d08720a1c06e91e1093205740ad80bd815204d40e691b9100654dc14a803b8082062c23b4037808a16ec1c18419006e01142dd8383083204ac0f58155090a00ec40c403787fe12040eb8ec503ee005409580dd044a00da05cd137008902ae5d780a080bf15740f3404581a2011402f80ab017258ac0b840b9808a034402f80ab0aba09241b3821f0a1a04c40478bd9022d02ae10f855d04920d9c0559287021d02ae2ae80051c1e06f4077853b0a1a023a02fc04501a2017c017802480bf17fc04e8005015602e4943805f24b6074492280a4817301b494780d88157027410f80050bfe0944943805f0ac21cec222822d04ae02ac35486a5017202f212bc4a10a1a2a44293824906ce04c45448a310fe21dd406090f7152e287c23a8a8e84a309bc11a41bb829a550c97c931e81a317fc06881bb032d034612880d1008906f604f903700d9034600281bd2d3a0342128c04504a20a040124251800a095c04e83a901a317fc06841d9824a04bc119417d8a42058452d8093829a0982022c1d9012601140fa410fa4aa18b2022c251000a01340f08c03250e036c286855d002a04c412e80dd090e053455784190bfe043c345817d0032208c2a58513030614840b0804506c21f8435186ed018a0bec5d0425d8bfe04d4116822504ba2d2c00c852083b3024c0ec81f484a30014026827103d507661028005009a5a740ec4093806a00142ff804d03ea0274943805f04a2036a01ac01d01260812002c0350009012e04f903703d50016025809f04d6001401281f5207a09ea002c04b013e00142509037004d0016078804b013e17fc002903d0e76009c00e8007043e08b450f80ab018209240988a30800b012c04f829924061e943d387d10f22487c002829b177207dc811429ba4061e943e8821f263608ea14cc0f10096027c20c81eb003a27fc1fd944101b909ae078841904d50a5e078850d0fc90a4e28c850d039d024e20c822523b2080c002800101250a4610d92cd02190a368a58024809301d40248406851312648879532850f04940a6923f2a850a1610d802901d10a0601781f484ff422c009427b8c4a065a0ecc61f01b5074e05581d8824f04d40e940b797ba02da01cc00f0071039e09380e682a70a1c0a942679766099a015cbdd0055037e1df80de80e30a2c0384279a2e21d920e9c07503a509ce1c1880e81af0094acf82348093035c024426f805e0132135c2250f45099e83194d1019d036631480d884c7353c1a7867880c30b740a6812300c246ac0e5426182aa040a12ec62904a34914050410f8c520284a2280dc806b106401a4027804e077a01ac035238a52aa004c123001102562498022804f094400e8027046a00d490187a70f2252ac0878024804f007404e8251004e02bc87987a50fa202541348c7d0c4a08ea04ac5c1043e106412480952b622d32128c25d001904160a5814d1eb208ca04ac249046609440a682c5020a025212fc4071eb249dc0c5942e84bb18a400e4257809a06f631282208007000c0de41ed800607b212ac0030d5d094e001864a84a3000c89d424f80063f42126c0031a4d092600183d28483000c633423f800638f211dc0031c7508e60018d2a846b000c6b042338006378a118c0031c7d08be0018d2e8457000c696422780063f2a110c0031b79086e0018f96842f000c7e2421380063f4a102c0031de107d60018ece83e7000c77941eb80063baa0f0c0031945077e0018e3483b7000c7de41d5800634520e8c0031f75073e0018fc0836b000c7dc41af800638da0d1c0031f9106860018db88333000c6d1419780063dba0cac0031eb505c60018f6882cf000c7b5415980063dca0abc0031ee1053e0018fc6827b000c6df413b80063efa099c0031fa904ae0018eec8233000c74d411780063a0a086c0031d3904260018e9e8207000c74c410180063a5a07dc0031d4103be0018d7481d3000c74740dd8006398a06dc0031ddd03660018dba8187000c7e140bf80063f3a05ec0031a3d02ee0018f98816b000c7c940b1800636b2057c0031c4d02960018f908143000c76e4091800633fa03cc0031f3501b60018db680af000c6e0404d8006360a012c0031c3100760018df6801b000c71c400798d2000e0068003009a0094003807701221034007801d00ae027401385691ec9015e0268025000e01dc048800d001e000c04e80271dcd013602b8025009a10342b440578006001c048800d001e00747b2804300d901360128091081a0034007800300ae010c0368c71009a145c9bc8959103a040c21991711d52540c28a9042809b000c02b804300da00340078091004a3c2c0268c250f1501b60128077012210340068261001e00740018cf7060e207408191711d1601b403c81d9054e01f2036c091001a003c00e840d004a040c745807519ee02847ac8f21029604b45cd4057801a003c04880071dcd00960488003001a003c00380570aaa078c01292af042206b42408771017e059c7d1848b1d29009600680570b060294048800f004a01b202bc0a5081a003405792af0422047c05884810aba1dc428b9379103a) (ReplayFast.packedGroup 6 0x139c01d8ff50902050c000809302c20284292826700260dbc28c8b99173e1fbc3a88ba0814302ac000403b87fe01cc93b81d72592082c24c82cf20210086010803b014208ec0cb80310521028600080a1004200ec0338639010501a6041836f09920274002814b02be01a419c835b06a20d5c39a80ed01e62a245548abf043a092c364869f04ee1ba2041c0fb00f20564796823080d301a41b781850f7a1eec8b89015239206546bc80ae80d303ec03c82310242020a033c09d0a3a088c02ec7f7276609248d58003223100ee01080a1091a107c000809d027202a457b80cd00ba13d428c90df00760324219822300d100ee7ac815b0272123487780a900ea03dc01d804100cd033611d819724de086a02ed2771eb202a409c805d0192031c219822325061d7c1898069018b071c4b990d880d305649d7823080bb3d640ad8139091a43bc93b80a900ea03dc01d837f001a01740ee86550d4a1a9c003822f038e082483f8a7880bb03dc7ac815b00ba18e4033c22f04bd00ee07b848d083e1474111827521be033401d94f080430284000809d004201a4086823b032e053409093d9216e4ad43ce84330a6a43ecac48249028a551c51c806716e101a604e8021083e010c2738ff501a21464062827508be036a010c41f0086139c01080d700d10316062823081b713d413a87f708b2057c141835b008e489c069c3ab01f1011e246841f07e60f7c2e7804681a3107c02184e71fea0274069806901ae003413a845f01a1035e2468075027202a47ac90ef018e06dc0ad82ae81a73fd404e80f500420034068c51d0fee057c1ad80cb84322a42006c00d0c7203160ac8865017d00460af835b06a20042010c0f701ea107c02184e7091a01d409c80a91eb243bc2038a29052a06fc2bc8b61031e489c22c8020814302840628217175e086a062c0010c72004a050c001013a010c7fa80c50186140c0508216818b04e40a840c382c2024c0008a5b0a4a02ae39e8012814306bc0b38865018501be329945880bf140c28681b480974274a4b811c803b494410d401582ce2ebc0ca400d8c6a0032005c20902d1000600281f30002002c00a84a1009500560058001003a05bc1ff843d0b9a123420f845303c22abc0a184810cfe404428e92c92b261fbc00a83290ded005606e80152b460dacacd401d801604ac00e81f5005602aa00ec12b001600040eb80dd091208141c1841707fe3b141eb80148017002c00e404d80ea107c0374029889205149de9655220a09b469f400987ee0022000c00503e607ac0058029003a013410284390a1a2abc3e381e101ba017c12481310dc2599c65d8833105e14e43c387fd01b60e4c7fa80010142322c100812b0932062202fc7c701ba10e42df80c50256105c24281f104e6028429c805e818b0e3c24c8050809b00a48a5804c80b31f1c086402983d6002c002801d03e607d4014812b00b200ac0f880a080b3027c0268717240900a6005801d07f6081400281f30a1a107c02c8ec50052037205cc5bf025100a60148248814700a408c409782960534b0c823281074b748e4407d8b9e1e0a03dc24902621b840148201022e1264105813501521924989808280ef00a4077406f88a6124c03a9011272500b609080f1005a41c40374061805a458a029c0eb014610cc5a0402fa0e601f2005c20500a600bc0188005001607cc06e8121259a4afc050805f9fea036a029c02f0062001400581f300a60284101950700f6034c0f540539fea4ae406d404f83a23fd40524037800a00dc084402f840a00bc0fa8077013a013c06e805303d64bbc050820300a9014e28681c1008a0284075922a809f01dc04e816f000a07cc054804f01422ebc09584990406014c0cd81ea80a704bc250841f28b2428c3cb814b100a3eac9e092ff0a4d013e1df804323d60f6caff4045829a07fc3de806e806f0534002850d038207fc05d87bd00a64bd201ac077009d00be102800b80160132013c1210219002e07889d2801333240054005801217fc002855d004e00bc116962b03d6087c12481ed02020d9c030402f8bfe08b402284390a1a12840138009000a15741c7825304920894017836703f2072c1be92af04222f445e98bb5018a1dcc16c8bcb17aa0bac5e6402f883200dc06e402780122f64002401b8a1a04d4070855d080209240988b4b0a424784270805e800b0114002810f0172006c002850d008a10e40dd84a100120e3c06b80070482074c119401b800a143402284390376006c01782328037001405c80450872143410f838f0bfe027406b8007048209241b381b1026206bc1168a8d15222a2451880c103722de450f8377152e0ad423a92e100d20eb45474005800a00d40138097003617fc04e81eb01ba051409082252411006e09b80a904ca2abc0f081eb092643bc020801a812f00d40138163008900de2e08286806b011489b801c800b002402280050bfe356c04b8c47226e361411682252b9e07dc17a91c1028a153451880cb041d002601b80d1006a514436b8419090207dc2e080090d9e043201ac03703b6034401b8035008a0e3c28684390376057408681bd0b561b5a0dec135043e17fc0d88131042e126411681cd1691062e883926b018d057601b800504410346022803501a21284087cc09004d036653b826314e1034601b80450476))) (q (ReplayFast.packedGroup 6 0x441a8804c80231cac3be801105160d6c02b40118e560132006c015218e0024000800d0022018a006c0470a1a149c8438ab7001a0dbc10940118026107c02184e700020024023850d002a00840a48403023e0044033828306b60d441ab80cb09be308c26f814b04d20cc4378876f1eaa10cc01c40678002002400a80130042100c023850d0022431c0a58149023e057c05380f501ca3fe40a9932704d22d042198bb5208a0b6c01c8361064a060c3de90f92a8612cc08685e114fd00e6286833103921b7425988350f86060c0c082430859004620f804309ce05241968327064200e4145835b0196136c00888a307d500461f9872b0ef60b8c00884df208e06441f18067047a2a3c546846f143d019e5118ab508de2aca01cc043218e057c05380f501ca01c49c6941902a62c1449a83da8043004c00a80090002008401c808907be019c03c824904a60d9c5158a37029a0df44b280e880f355c401c40699496091452a4067807202241ef8013002a002400090c700ce01a41498527210e2adc51f836f039e049407d4069883e1cac1af804c80cf000400a802100c70f149c6815f06b603e201cc021002a002401c806303b2077c090810080c728ac0a68101046603a4953811680b70fbc24a82590ade091c37886b305c500e60008009002a008401c8013218e00a4028805b00bb0a4c041908722dd016e395804d05160d6c1b980578022168430a40518002138c026828b06b6004430a85a301f10136863815f051e4e340a9909d125d00e61e2804703b228e2010c013083e0054004800100863fd4010808907ba00e402684ef10c61cac1498a3f14b605ac0b68a27156e03dc1bf404d8072149cab8824904a60d9c5158a37029a1dcc080810d0dc2291a01cd5710053092412991ab06ce28da010c403008e14340ec8a3f004228ac0a68027821a08cc08b886502310086449841f09b6137c70583bb0c1a08645184013802a0024000809302c2148402f8a5b013a004c08f8141010209245ca911d040e1eec10b90c50219004e000800900be0054049852102c22c64009803901a203b4092863903b5004e7fa8012802b00240008075002a107c24c8021026a478457b90ef02b6009c014852721be02f2014d1e1083e1cac01483df106100a639591e102b6126409a90ef015201d41058265003e0a540e195f2804f04d405b80290a4e009c1098635017d00a609a8af7009a0f7c8f0815b093204d4877841f0051013624c9215026a02a4105808d062e0c441859153018e518c171404b8932107c3958c7f038a012a014c075186a02f2010c0150012000404e802900ea100c2298021026e09240ce821506ce0f2c53b81b9163a0ddca99827d03ca4274056402188060082014c0750806114c20f8ff5008e14340108029026e149c124871306fa0a249ab883e808f077c0b881db10ca0742014c0750806114c01081370492067410a836714fa29dc0dc8773163a0ddc15682ec8043107c24c8051086d005600480010a42005409a802100be00e4068836f00520f748ee810b21de3cc48c19087198e3d4c60a8c1708ea2be2014c03900be00fc09a852101520234093819300c63b14337402784ce0f146138639044d008601f8135004207340854021808602a424d819300c6044a00ac0090a4202a4000809d01420a4c0098ff501a20dbc55b837d1c5204dc1328d9709960dfa009c04d0025002600480152cea0024000809f206e005401080290892474c0238027009b18e431f8226808f40dc28e805c8053000404f80c30a06068410b800b035d008606a9674802b0004004809f206e00540108029078e019c013836f0a322ac4714803b078e027c81b8069008e295a01dc23b021a00b411040298002002404f9037002a008401d8028808f0534082800b01dd00ee246841f0d1a027c28e82750fee1cac22f845902be0a0c1ad804701a61872010c0150002002404f9037004200a428e82230e5e54c405780b1035605a2010c13915ee00540008009013e40dc0108029804e18e411d822103f605a2013c21300ae002c11840219eb204e4246841f0a3a437c026922d079e28e4562817902f628948978ab0802b002404f80150186140c28c8039034500560008009013e40dc09c8f5919c2550407180e500b60f1c0668015144a2b0c078846f275e08d2004c0010042427c224803b083e1234004868d004e40dc85e866b00c600a2013c41f07ee00248a192ef0892027403390c100f20dbc04a8027028a0df4055c215033a29da013c09d091a55bc25f802702be138c1a88684812b0534076402794ba28ac31c802704a901e6109807926ca08c201dd2ef089202541388001013a030c28181af042e040c05a820900a90086000802100e6050c1ff80c90156107c2468453087a035c01d868d01b61464076814d01ba5954ada80ce81db18e408640cf87fe050c03990112242564c34a80ce81bb0dbc07581850f7640548e486390435036e10980fb00f2104c01e80ff1d8a092201dd2770cca00ec161824d2666024206bc48d061d02ae1ff8481028600040eb809302c202ac29280d106de14645cc87ef0982130c5ba91fb02e903460d18baf00f1032601083ff206e050c0398bdd083a010c27380c9091a114c21e90110b9a3d54ac986710d221a5485680ce819300845ee841d0086) (q (ReplayFast.packedGroup 6 0x2004999813d016e02ea004c0050006093c2868001047e0824037812f0012053a008c703014200441ff81471ce500460018005001a04241278001047e0824003d3910f3e001c3cb400d8e060014001824f000204fc0cf851d1ce600cca9883f7047e10cc9d78156801705340d24009815204dc682814b2c0600ba003c787020e4c5a001c00100120034009809f000e092400196631772094c0fb800b0a1a00443de87b30fa20054371810c802b43e437086d10bc900462869197023603ba005c1d503b600840f4801080070004003824906ce004c004800b0006009c11d4003800e0004009809f04920d9c00180090016143400f400b8492077c036812d00c1001e009809f001a2c4c00980090002002c28680070076001c00080090026002c0ec850d0026002400081fd002a05342438017004a00ba00bc14d03fa08d407885bf0432444200ac0ef02d208ca003c00100120034009800b0a1a027c00281372a6a001c9e99305047608a410c812f1461001e09b8af7271e0b7404f82692a0654d42268445260a0054097800723de15b4890818d0a6615dc0244015947e00742904013801a00240008013002a09241298017005600842868029021a086c0a684870236104c345402984925a7431a80a280430d9c08080a5029a3cdc3d387a9101243ecaa285e902fd005e1298001013a052401483a914560534010810c802b003434e8013001a0024000809d002a143400b823b021a01140e080eb2456086a00bc001002600240068015013a14340be81d9000a005c0fe8039070a104c01e9365017208ca01cc50d015e03a40a68487008a009685c80530b3900762648a33147e149c39e872b1492007451b836d06c6096c3eb8720803b1cf43ba8a450c6a059200bc41f21a6010c8f5922b077e07bc354857701be0ed400e8017016603041f083ed0739007613484c905ba224c5198a3f148a28a429384dd28d61cf43788a490fb2291c865871a802b076c31a804c80270034004800100260fec0158135011a005412490fd04160d9c290805f024e1274824801d02622dac5c2915d0dc22c640aa8216803b02945d781b4802b004c09a93150019004e0068001013a004c1248367000600542868131004a08eca2c879d21f6061c075922b00390096124800306ce027400fc6e1042a29dc53e88fd15050056000809d001a00240ed83a90021004e006813715ee00541268012802b0004006813715ee54d400980f50d52001c0b993650121004e05480750ada09a4a9a854f031a11e40d4400d80120004006809f002a004c587824904a60d9c00f850d02fa00940cb914b04410096286824900f61ffc03b401f82e20404036814d01e24f8c3e0817e80270004005850d0026007c21c8b91229603ba00fc199005a045a00ac001001a027c00480a9002a09241b3801f007e51041ef804b0526443200fc00106ce002c009829704420664370962c802b02a400a8583001a027c00482dd026e007c01f91e12882021c47f83df062e0c44185804b22a6031c149852716c62a8c062816515b5007e09b8af701520054000800d013e0024005850d002604bc51f85210932341447f801f21de056c012809904860824013c2970441009618591931701002e0ef81db001601b200ac001001a027c004801500720094ab8824904a6015c0b881d10a6e01b2012c047004e14343e38199005a009200ac001001a0f3c04f800901520054124836715621fc40278135007e47849628115176a2c72027c2490006537200ac3cf0002027c09b95711472011c0978013851a08d2006c00900020054009800d013a01442c18ff50072016c124804f0a1a0164286811701d210e40319666809f013c1bd810080b7083402d850d00ba0534092809b03c610cca9f954301d6205202ec141011a0f7c7fa80e912ca18e407d405b8282160c106808d07be013c4b28639039d0146000800d002a002401c80510492094c02b801080a3019404e40218c6a0462006c013083e005400480010042047c0068141049201442c18ff5007201748d58067009e040403e814d22be016c52940678a1a1b8402c811701d210e42598063910a20aa02ec2490072081c1b38073023e29dc042845300ba29540a68101022e1b8421c90e720922aca02ec14b04920d9c039845305ae2aa402d850d223a1eec80a91c90509016e12482c502010146010800d0282092408f80150012000401c805100af1434370805700b31e04837811a80af045c045811880a3004401cc1db00b2065a008c63503a100360108015001200040a4800d0022160c7fa804d0a1a015c0a68a5b0a4e00e4028405780ae08ca028c013001a004461b8015004200240a480010b0601347fa805108060174088805b03c609a40d680690a6a053404b9491022d01360ef81db04120132028c05103a9017661b872b1fea160c0fb832d062a1de403586b3009a01442a481e30ce201a424a814d012e015e07492e7022d014607e8b1b25ce0902026c1df009e01540804011801a0054010800902920004023850d004e053452d8527002200e60a6811f06c20c84047823714990046009872b001a000400a8027029a298439e800900420524264800514aa0d8c39088870fb600441218a4c80230cb41938a5f16ca2942006c0150012004c00090c7001a3fd4028805d0e56) (ReplayFast.packedGroup 5 0x440008003000e0014084813b001a04f2000c001001e157400880090006001c00281090276094c124800b03e6053428684870236006434584130175003e00880090002000c00383f9000a042411f813b001e00dc0e080bb077e3d5c20d8c85284d0046004925b00010036078850d058d0026004800d000215740018007000a04240ab824903e604ec129814d06ce1434416883a801b58ac00040098012000c0038001000a04240ab823f029a0484821879f0f2e1e743c390130fa620ec09d83fd091a039c12481450e164ed426240098002001c001800500121574005c0050212053c124800b03e5002611f810902ae10540a74007800e000c000800501c204ec0f9822d0432006a003c003000e0034002823f027a2dbc09d40078002001c001800d002200141158239047e04ec004812f017649440f94011801a001c0008003001f001411f814f027607c497d80bb0866208a006c00124b6001a004c3f90365001e00180070002001411f8157027a452c9f1806102761e3c09682790e160922003c0070006001411f8157226e04ea003c003000200141fe8009000e10141f38f590296124c11f8157025a00c4965803d017647c49da80228013000c0008005000e04e457b849325ae43bc7ac927701520f9c03a822b0492579c3a0938f04ca138422180411ea619c4063852d06225892003c49300020ff40018075000a0fac09c81a715ee08ac2254003801e00060018001000a093c0088361000e04ec004850d049205dc0a7800d003e02a40dc8135231d003612782490dc208fc14b962d027a3f3401a8156800f00440018001000a001c124837d0fe200341ff81430902004c08491ab0016053c246851d1ce612fc3b390f509da106c8594013892602a4877818a801b00140018001000e00441b0809d049e0924103821504320362003c011000a000c000800707fe051c240832304fe422c7398132800f0014001824f000208fc104800d000e0422006c00500060004006801280230014001824f000200441248367040e005c09d850d026205dc370814f002a455400e801f80b2042200ec499026a327a00bc00500060004009801507fe0004008824906ce0014001801702120534091800b029e14740a18b1124964a7cacd40178d9e0056000801104920d9c04e80aa8023000c000800500120044009d08b02650026002800302760024084801302824c5400180050276002408487c702ad004e0028003049e1434000823f013a082402a8045279600b405d80eb02ae48ac09e4009800a000c127813b0002002403f814f09325864a88814b0586)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40027 : (runProg 6 (evenMask 217) (s40027,get4 s40027 0) p40027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h16 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h88 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s40027 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1104 21),Z4672,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1941 101),Z5596,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2808 56),(R Z6980 u88 88),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z287,Z3879,Z287,Z287⟩,⟨(R u91 Z1382 91),(R Z4810 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6262 u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2953 57),Z7353,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z628,Z4136,Z628,Z628⟩,⟨Z1518,(R Z5018 u36 36),Z1518,Z1518⟩,⟨(R u44 Z2441 44),Z6578,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3199,(R Z7678 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4424,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5171,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2646,(R Z6820 u88 88),Z2646,Z2646⟩,⟨Z3317,Z7760,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z4738 u8 8),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5752,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2861 56),Z6998,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z3992 u8 8),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u27 Z1399 27),(R Z4830 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,(R (R Z6463 u88 88) u104 104),Z2329,Z2329⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7376 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4192,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1540,(R Z5078 u36 36),Z1540,Z1540⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z6617 u104 104),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3236,Z7695,Z3236,Z3236⟩⟩,⟨⟨(R u82 Z924 82),Z4496,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1765,Z5296,Z1765,Z1765⟩,⟨Z2682,Z6839,Z2682,Z2682⟩,⟨Z3380,Z7784,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3757,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 Z1214 56),(R Z4762 u8 8),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2148,Z5966,Z2148,Z2148⟩,⟨(R u56 Z2878 56),Z7022,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4022 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1446,(R (R Z4859 u8 8) u36 36),Z1446,Z1446⟩,⟨Z2378,(R Z6492 u88 88),Z2378,Z2378⟩,⟨(R Z3103 u108 108),(R Z7637 u88 88),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u74 Z714 74),Z4272,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1560 27),Z5101,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2565 u18 18),Z6678,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨(R u56 Z3266 56),Z7719,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u91 Z977 91),Z4550,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1854,Z5403,Z1854,Z1854⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6862 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3472,(R Z7807 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z184,Z3835,Z184,Z184⟩,⟨(R (R Z1332 u10 10) u18 18),(R Z4783 u8 8),(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R Z2217 u108 108),Z6064,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2936 121),(R Z7334 u88 88),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4076,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1502,(R Z4891 u8 8),Z1502,Z1502⟩,⟨Z2417,(R Z6538 u104 104),Z2417,Z2417⟩,⟨Z3178,(R Z7655 u88 88),Z3178,Z3178⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4336,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1606,Z5129,Z1606,Z1606⟩,⟨(R u82 Z2586 82),(R Z6723 u104 104),(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨(R u56 Z3284 56),Z7737,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R u82 Z1030 82),Z4612,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1893 101),Z5443,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2768 56),Z6923,(R u56 Z2768 56),(R u56 Z2768 56)⟩,⟨Z3570,Z7838,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1111,Z4692,Z1111,Z1111⟩,⟨(R u37 Z1960 37),(R Z5608 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2815 56),(R Z6984 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R Z295 u66 66),Z3883,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u91 Z1387 91),(R Z4815 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2291 37),(R Z6449 u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2973 121),Z7359,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4150 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1527,Z5029,Z1527,Z1527⟩,⟨(R u44 Z2446 44),Z6588,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3203,(R Z7682 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z830,Z4440,Z830,Z830⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5178,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2651,(R Z6825 u88 88),Z2651,Z2651⟩,⟨Z3339,Z7764,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z4748 u8 8),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u121 Z2100 121),(R Z5772 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2866 56),Z7003,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4000 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1403 27),(R Z4838 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,(R Z6471 u88 88),Z2345,Z2345⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7386,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z680,(R Z4216 u36 36),Z680,Z680⟩,⟨Z1544,Z5083,Z1544,Z1544⟩,⟨(R u57 Z2490 57),(R Z6621 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3241,Z7700,Z3241,Z3241⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4512,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨Z1797,Z5366,Z1797,Z1797⟩,⟨Z2689,Z6846,Z2689,Z2689⟩,⟨Z3386,Z7788,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3780,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4767 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2161 74),Z5986,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u56 Z2884 56),Z7026,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z4032 u8 8),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1470,(R (R Z4863 u8 8) u36 36),Z1470,Z1470⟩,⟨Z2382,(R Z6502 u104 104),Z2382,Z2382⟩,⟨(R u57 Z3118 57),(R Z7641 u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z721 u80 80),Z4288,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1571 27),Z5106,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u82 Z2571 82),Z6696,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3271,Z7723,Z3271,Z3271⟩⟩,⟨⟨Z989,(R Z4564 u36 36),Z989,Z989⟩,⟨(R Z1867 u104 104),Z5417,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u101 Z2732 101),Z6873,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3510,(R Z7811 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3858,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R (R Z4789 u8 8) u36 36),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2222,(R Z6072 u104 104),Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R Z7339 u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z560,Z4092,Z560,Z560⟩,⟨Z1506,Z4910,Z1506,Z1506⟩,⟨Z2429,Z6554,Z2429,Z2429⟩,⟨Z3182,(R Z7659 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R Z776 u71 71),Z4360,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1621,Z5136,Z1621,Z1621⟩,⟨Z2600,Z6728,Z2600,Z2600⟩,⟨Z3296,(R Z7742 u104 104),Z3296,Z3296⟩⟩,⟨⟨(R u21 Z1044 21),Z4628,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1897 101),(R Z5454 u36 36),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2788,Z6928,Z2788,Z2788⟩,⟨Z3591,Z7846,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1140 82),Z4722,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u37 Z1970 37),Z5691,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2850,Z6989,Z2850,Z2850⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z3976 u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u91 Z1391 91),(R Z4819 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2310 101),(R Z6454 u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2977 121),Z7366,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z647,Z4160,Z647,Z647⟩,⟨Z1531,Z5062,Z1531,Z1531⟩,⟨(R u16 Z2450 16),Z6598,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3207,(R Z7686 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u82 Z910 82),Z4464,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5191,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2658 56),Z6829,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3353,(R Z7770 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z4754 u8 8),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2112,Z5789,Z2112,Z2112⟩,⟨(R u56 Z2870 56),Z7007,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4008 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1423 91),(R (R Z4849 u8 8) u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2353 u38 38),(R Z6480 u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3074,Z7393,Z3074,Z3074⟩⟩,⟨⟨(R u16 Z687 16),Z4242,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1548,Z5090,Z1548,Z1548⟩,⟨(R u121 Z2529 121),Z6658,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3251,Z7704,Z3251,Z3251⟩⟩,⟨⟨(R u27 Z941 27),Z4526,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1811,Z5382,Z1811,Z1811⟩,⟨(R Z2696 u120 120),Z6853,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3441,Z7792,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3787,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4771 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,Z6020,Z2170,Z2170⟩,⟨(R u57 Z2923 57),Z7031,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4044 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1489,(R Z4869 u8 8),Z1489,Z1489⟩,⟨Z2401,Z6520,Z2401,Z2401⟩,⟨(R u121 Z3138 121),(R Z7646 u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 (R u7 Z729 7) 16),Z4308,(R u16 (R u7 Z729 7) 16),(R u16 (R u7 Z729 7) 16)⟩,⟨(R u91 Z1585 91),Z5113,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2578,Z6702,Z2578,Z2578⟩,⟨(R u56 Z3275 56),Z7727,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R Z1012 u18 18),(R Z4580 u36 36),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R u37 Z1879 37),Z5422,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2748 u85 85),Z6878,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3519,(R Z7815 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3862,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u27 Z1364 27),(R Z4799 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2229 44),Z6093,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2945 121),Z7344,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4112,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1510,(R Z4981 u36 36),Z1510,Z1510⟩,⟨Z2433,Z6560,Z2433,Z2433⟩,⟨Z3188,(R (R Z7664 u88 88) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u16 Z783 16),Z4372,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1628,(R Z5151 u36 36),Z1628,Z1628⟩,⟨Z2623,Z6768,Z2623,Z2623⟩,⟨Z3303,(R Z7746 u104 104),Z3303,Z3303⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4648,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1902 101),(R Z5467 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2799,(R Z6971 u88 88),Z2799,Z2799⟩,⟨Z3615,Z7852,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u7 Z1151 7) 21),Z4732,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5736,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R Z2856 u120 120),(R Z6993 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),(R Z3984 u8 8),(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1395 27),(R Z4826 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),(R Z6459 u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2981 121),(R Z7372 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z668,Z4180,Z668,Z668⟩,⟨Z1536,Z5066,Z1536,Z1536⟩,⟨(R u44 (R u16 Z2454 16) 44),(R Z6610 u104 104),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3211,Z7691,Z3211,Z3211⟩⟩,⟨⟨(R u82 Z916 82),(R Z4476 u36 36),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R Z1760 u66 66),Z5261,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2675,Z6834,Z2675,Z2675⟩,⟨Z3373,(R Z7774 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1206,(R (R Z4758 u8 8) u36 36),Z1206,Z1206⟩,⟨(R u44 Z2128 44),Z5850,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u56 Z2874 56),(R Z7012 u104 104),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4014 u8 8),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1427 91),(R Z4853 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2371,(R Z6488 u88 88),Z2371,Z2371⟩,⟨(R Z3099 u108 108),Z7397,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u74 Z704 74),Z4256,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1553,Z5096,Z1553,Z1553⟩,⟨Z2553,Z6666,Z2553,Z2553⟩,⟨Z3260,(R Z7709 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u91 Z967 91),Z4542,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1815,Z5394,Z1815,Z1815⟩,⟨Z2700,(R Z6858 u104 104),Z2700,Z2700⟩,⟨Z3449,(R Z7803 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z174,Z3827,Z174,Z174⟩,⟨Z1307,(R Z4776 u8 8),Z1307,Z1307⟩,⟨Z2207,Z6040,Z2207,Z2207⟩,⟨(R u121 Z2932 121),Z7035,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4056,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1498 u85 85),(R Z4884 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2409,Z6525,Z2409,Z2409⟩,⟨(R u121 Z3150 121),(R Z7650 u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u7 Z739 7),Z4322,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u91 Z1592 91),Z5120,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u82 Z2582 82),Z6715,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3280,Z7732,Z3280,Z3280⟩⟩,⟨⟨(R u82 Z1018 82),Z4592,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1889 101),Z5432,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2757 56),Z6883,(R u56 Z2757 56),(R u56 Z2757 56)⟩,⟨Z3563,Z7834,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3873,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1378 91),(R (R Z4803 u8 8) u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2236 44),(R Z6246 u88 88),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2949 57),Z7349,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4126,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1514,Z5005,Z1514,Z1514⟩,⟨Z2437,Z6566,Z2437,Z2437⟩,⟨Z3195,(R Z7674 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z790 16),Z4412,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1654 u88 88),Z5159,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2639,Z6774,Z2639,Z2639⟩,⟨(R Z3312 u120 120),Z7756,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u21 Z1097 21),Z4664,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1937 101),Z5493,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2803 u120 120),(R Z6976 u88 88),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1105 21),Z4676,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1957 u104 104),(R Z5598 u36 36),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u56 Z2810 56),(R Z6981 u88 88),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z289,Z3880,Z289,Z289⟩,⟨(R u91 Z1383 91),(R Z4811 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,Z6270,Z2276,Z2276⟩,⟨(R u57 Z2954 57),(R Z7354 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z634,Z4140,Z634,Z634⟩,⟨Z1519,Z5021,Z1519,Z1519⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6580,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3200,(R Z7679 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4428,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5175,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2647,(R (R Z6821 u88 88) u104 104),Z2647,Z2647⟩,⟨Z3319,Z7761,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3694,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R u7 Z1162 7) 21),(R Z4740 u8 8),(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u57 Z2067 57),(R Z5761 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2862 56),Z6999,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z406,(R Z3994 u8 8),Z406,Z406⟩,⟨(R u27 Z1400 27),(R Z4831 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2336,(R (R Z6464 u88 88) u104 104),Z2336,Z2336⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7383,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4198,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1541,Z5079,Z1541,Z1541⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6618 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3237,Z7696,Z3237,Z3237⟩⟩,⟨⟨(R u82 Z927 82),Z4504,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1787 u36 36),Z5297,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2683,(R Z6840 u104 104),Z2683,Z2683⟩,⟨Z3382,Z7785,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3775,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 Z1216 56),(R Z4763 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u74 Z2150 74),Z5968,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u56 Z2879 56),Z7023,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4024 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1447,(R (R Z4860 u8 8) u36 36),Z1447,Z1447⟩,⟨Z2379,Z6494,Z2379,Z2379⟩,⟨Z3105,(R Z7638 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z715 74),(R Z4276 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1565 27),Z5103,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2567 u18 18),Z6682,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3268,Z7720,Z3268,Z3268⟩⟩,⟨⟨(R u91 Z979 91),Z4552,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1860,Z5405,Z1860,Z1860⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6870,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3475,(R Z7808 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z185,Z3837,Z185,Z185⟩,⟨(R u82 Z1344 82),(R Z4784 u8 8),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2219 u108 108),Z6066,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2937 121),(R (R Z7335 u88 88) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4080,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1503,(R Z4901 u8 8),Z1503,Z1503⟩,⟨Z2418,Z6548,Z2418,Z2418⟩,⟨Z3179,(R Z7656 u88 88),Z3179,Z3179⟩⟩,⟨⟨(R Z773 u80 80),Z4342,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1614 16),Z5131,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u82 Z2587 82),Z6725,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3291,Z7738,Z3291,Z3291⟩⟩,⟨⟨(R u82 Z1031 82),Z4616,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1894 101),(R Z5444 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2771,(R Z6924 u104 104),Z2771,Z2771⟩,⟨Z3572,Z7839,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3647,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1115,Z4700,Z1115,Z1115⟩,⟨(R u37 Z1961 37),Z5636,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2824,Z6986,Z2824,Z2824⟩⟩,⟨⟨(R Z296 u66 66),Z3884,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u91 Z1388 91),(R (R Z4816 u8 8) u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2296 37),(R Z6450 u88 88),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2974 121),Z7360,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4152 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1528,Z5033,Z1528,Z1528⟩,⟨(R u44 Z2447 44),Z6590,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3204,(R Z7683 u88 88),Z3204,Z3204⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4448,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5180,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2652 56),(R Z6826 u88 88),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3341,Z7765,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3742,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4751 u8 8),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),(R Z5774 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2867 56),Z7004,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4002 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1404 27),(R (R Z4839 u8 8) u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,(R Z6472 u88 88),Z2348,Z2348⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7388,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z681,Z4224,Z681,Z681⟩,⟨Z1545,Z5085,Z1545,Z1545⟩,⟨(R u121 Z2516 121),(R Z6622 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3245,Z7701,Z3245,Z3245⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z4516 u36 36),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨Z1799,(R Z5376 u36 36),Z1799,Z1799⟩,⟨Z2693,Z6847,Z2693,Z2693⟩,⟨Z3388,Z7789,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4768 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u74 Z2162 74),(R Z5998 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u56 Z2885 56),Z7027,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4038 u8 8),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1476,(R (R Z4865 u8 8) u36 36),Z1476,Z1476⟩,⟨Z2388,(R Z6504 u104 104),Z2388,Z2388⟩,⟨(R u121 Z3132 121),(R Z7642 u88 88),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z724,Z4292,Z724,Z724⟩,⟨(R u27 Z1572 27),Z5108,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2573,Z6698,Z2573,Z2573⟩,⟨(R u56 Z3272 56),Z7724,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z995,(R Z4568 u36 36),Z995,Z995⟩,⟨(R Z1868 u108 108),Z5418,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u101 Z2734 101),Z6875,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3512,(R Z7812 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3859,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u82 Z1351 82),(R Z4792 u8 8),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u44 Z2224 44),Z6078,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2941 121),(R Z7340 u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z565,Z4096,Z565,Z565⟩,⟨Z1507,Z4914,Z1507,Z1507⟩,⟨Z2430,Z6556,Z2430,Z2430⟩,⟨Z3184,(R (R Z7661 u88 88) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u16 Z778 16),Z4362,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1622 16),Z5141,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2615,Z6729,Z2615,Z2615⟩,⟨Z3297,(R Z7743 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u21 Z1057 21),Z4632,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1898 101),Z5457,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2796,Z6929,Z2796,Z2796⟩,⟨Z3603,Z7847,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1141,Z4724,Z1141,Z1141⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z5710 u36 36),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R Z2853 u120 120),Z6990,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z3978 u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u91 Z1392 91),(R Z4820 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2311 101),(R Z6456 u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2978 121),Z7367,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z648,Z4162,Z648,Z648⟩,⟨Z1533,(R Z5063 u36 36),Z1533,Z1533⟩,⟨(R u16 Z2451 16),Z6600,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3208,(R Z7687 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u82 Z911 82),Z4468,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5208,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 Z2660 56),Z6830,(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3355,(R Z7771 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3747,Z88,Z88⟩,⟨Z1202,(R Z4755 u8 8),Z1202,Z1202⟩,⟨Z2117,Z5793,Z2117,Z2117⟩,⟨(R u56 Z2871 56),Z7008,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4010 u8 8) u36 36),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1424 91),(R Z4850 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2355 u38 38),(R Z6482 u88 88),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3089,Z7394,Z3089,Z3089⟩⟩,⟨⟨Z691,Z4244,Z691,Z691⟩,⟨Z1549,Z5091,Z1549,Z1549⟩,⟨Z2537,Z6660,Z2537,Z2537⟩,⟨Z3252,(R Z7706 u104 104),Z3252,Z3252⟩⟩,⟨⟨(R u27 Z945 27),Z4528,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1812,Z5383,Z1812,Z1812⟩,⟨Z2697,Z6854,Z2697,Z2697⟩,⟨Z3443,Z7793,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3811,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4772 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2172 44),Z6026,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2929 57),Z7032,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4046 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1494 u85 85),(R Z4876 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2403,Z6521,Z2403,Z2403⟩,⟨(R u121 Z3143 121),(R Z7647 u88 88),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 (R u7 Z732 7) 16),Z4312,(R u16 (R u7 Z732 7) 16),(R u16 (R u7 Z732 7) 16)⟩,⟨(R u91 Z1586 91),Z5115,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2579,Z6706,Z2579,Z2579⟩,⟨Z3277,Z7729,Z3277,Z3277⟩⟩,⟨⟨(R Z1013 u18 18),(R Z4582 u36 36),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u37 Z1880 37),Z5424,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,Z6879,Z2753,Z2753⟩,⟨Z3524,(R Z7816 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3864,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1368 27),(R Z4800 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 Z2230 44),Z6094,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2946,(R Z7345 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4114,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1511,Z4982,Z1511,Z1511⟩,⟨Z2434,Z6561,Z2434,Z2434⟩,⟨Z3192,(R (R Z7665 u88 88) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u16 Z784 16),Z4380,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1636,(R Z5154 u36 36),Z1636,Z1636⟩,⟨Z2626,Z6769,Z2626,Z2626⟩,⟨Z3306,(R Z7747 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4652,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1903 101),(R Z5468 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2800 u120 120),(R Z6972 u88 88),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1152 21),(R Z4733 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1995 101),Z5737,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2857 u120 120),Z6995,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),(R Z3986 u8 8),(R (R (R Z402 u71 71) u88 88) u104 104),(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨(R u27 Z1396 27),(R Z4827 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),(R Z6460 u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2982 121),(R Z7373 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z669,Z4182,Z669,Z669⟩,⟨Z1537,Z5070,Z1537,Z1537⟩,⟨(R u16 Z2455 16),(R Z6612 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3232,Z7692,Z3232,Z3232⟩⟩,⟨⟨(R u82 Z918 82),Z4484,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R Z1761 u66 66),(R Z5269 u36 36),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2676,Z6836,Z2676,Z2676⟩,⟨Z3375,(R Z7775 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3753,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u56 Z1208 56),(R Z4759 u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 Z2129 44),Z5851,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u56 Z2875 56),(R Z7013 u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4016 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1428 91),(R Z4856 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2374,(R Z6489 u88 88),Z2374,Z2374⟩,⟨Z3100,(R Z7633 u88 88),Z3100,Z3100⟩⟩,⟨⟨Z705,Z4260,Z705,Z705⟩,⟨(R u27 Z1554 27),Z5097,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2562,Z6670,Z2562,Z2562⟩,⟨Z3263,(R Z7710 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z970 91),Z4544,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1817,Z5400,Z1817,Z1817⟩,⟨(R u37 Z2703 37),(R Z6859 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3469,(R Z7804 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z175,Z3828,Z175,Z175⟩,⟨(R (R Z1328 u10 10) u18 18),(R Z4777 u8 8),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨Z2209,(R Z6054 u88 88),Z2209,Z2209⟩,⟨(R u121 Z2933 121),Z7036,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4060,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1499 u85 85),(R Z4886 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2412,Z6530,Z2412,Z2412⟩,⟨Z3155,(R Z7651 u88 88),Z3155,Z3155⟩⟩,⟨⟨Z763,Z4324,Z763,Z763⟩,⟨(R u91 Z1596 91),Z5125,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2583 82),(R Z6719 u88 88),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨(R u56 Z3281 56),(R Z7733 u104 104),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R u82 Z1019 82),Z4596,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1890 101),(R Z5433 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2758,(R Z6920 u88 88),Z2758,Z2758⟩,⟨Z3564,Z7835,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3874,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1379 91),(R Z4805 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2239 44),(R Z6248 u88 88),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2950 57),Z7350,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,⟨Z1515,Z5010,Z1515,Z1515⟩,⟨Z2438,Z6568,Z2438,Z2438⟩,⟨Z3196,(R Z7675 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z793 16),Z4416,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1655 u80 80),Z5162,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2641,Z6776,Z2641,Z2641⟩,⟨(R Z3314 u120 120),Z7757,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u21 Z1098 21),Z4666,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1938 101),Z5507,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2804,(R Z6977 u88 88),Z2804,Z2804⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1109,Z4684,Z1109,Z1109⟩,⟨Z1958,Z5601,Z1958,Z1958⟩,⟨(R u56 Z2811 56),Z6982,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨(R u91 Z1384 91),(R Z4813 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2278 37),Z6285,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2955 57),Z7356,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4142,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1520,Z5022,Z1520,Z1520⟩,⟨Z2443,Z6582,Z2443,Z2443⟩,⟨Z3201,(R Z7680 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4432 u36 36),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5176,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2648 56),(R Z6823 u88 88),(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3322,Z7762,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R (R Z4741 u8 8) u36 36),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u121 Z2093 121),(R Z5765 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2863 56),Z7000,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z429 u10 10),(R Z3996 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1401 27),(R Z4835 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2341,(R Z6469 u88 88),Z2341,Z2341⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7384,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4204,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1542,Z5081,Z1542,Z1542⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z6619 u104 104),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3239,(R Z7697 u104 104),Z3239,Z3239⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4506,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R Z1788 u36 36),Z5316,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2687,Z6842,Z2687,Z2687⟩,⟨Z3384,Z7786,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3776,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 Z1219 56),(R Z4765 u8 8),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u74 Z2152 74),(R Z5982 u88 88),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u56 Z2880 56),Z7024,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4026 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u21 Z1455 21),(R (R Z4861 u8 8) u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2380,Z6496,Z2380,Z2380⟩,⟨(R u57 Z3106 57),(R Z7639 u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4280,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1566 27),Z5104,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2568,Z6690,Z2568,Z2568⟩,⟨(R u56 Z3269 56),Z7721,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u91 Z980 91),(R Z4556 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5409,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6871,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3508,(R Z7809 u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z186,Z3841,Z186,Z186⟩,⟨(R u74 Z1345 74),(R Z4785 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2220 u108 108),Z6068,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2938 121),(R Z7337 u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4084 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1504,(R Z4902 u8 8),Z1504,Z1504⟩,⟨Z2421,Z6550,Z2421,Z2421⟩,⟨Z3180,(R Z7657 u88 88),Z3180,Z3180⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4348,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u16 Z1618 16),Z5132,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2588,Z6726,Z2588,Z2588⟩,⟨Z3293,Z7739,Z3293,Z3293⟩⟩,⟨⟨Z1035,Z4620,Z1035,Z1035⟩,⟨(R u101 Z1895 101),Z5447,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2778 u38 38),Z6926,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3575,Z7840,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1138 82),Z4704,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5656,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2845,Z6987,Z2845,Z2845⟩⟩,⟨⟨(R Z298 u66 66),Z3886,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u91 Z1389 91),(R Z4817 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),(R Z6451 u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2975 121),Z7361,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4154,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1529,Z5039,Z1529,Z1529⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6592,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3205,(R Z7684 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4452,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5181,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2654 56),(R Z6827 u88 88),(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3351,Z7766,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3743,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z4752 u8 8),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u121 Z2106 121),(R Z5776 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2868 56),Z7005,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4004 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1421 91),(R Z4842 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2350 u38 38),(R Z6474 u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3052,Z7389,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z685 16),Z4226,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1546,Z5088,Z1546,Z1546⟩,⟨(R u121 Z2523 121),(R Z6624 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3246,Z7702,Z3246,Z3246⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4520,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1800,(R Z5377 u36 36),Z1800,Z1800⟩,⟨(R Z2694 u120 120),(R Z6848 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3390,Z7790,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3784,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4769 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u74 Z2163 74),(R Z6000 u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2915 57),Z7028,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z4040 u8 8),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1477,(R (R Z4866 u8 8) u36 36),Z1477,Z1477⟩,⟨Z2389,Z6510,Z2389,Z2389⟩,⟨(R u121 Z3136 121),(R Z7643 u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 (R u7 Z726 7) 16),Z4296,(R u16 (R u7 Z726 7) 16),(R u16 (R u7 Z726 7) 16)⟩,⟨(R u91 Z1580 91),Z5109,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u82 Z2574 82),Z6700,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨(R u56 Z3273 56),Z7725,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z1008,(R Z4572 u36 36),Z1008,Z1008⟩,⟨(R (R Z1869 u104 104) u108 108),Z5419,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u101 Z2738 101),Z6876,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3515,(R Z7813 u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3860,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u74 Z1352 74),(R Z4793 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2226 44),Z6086,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2942 121),(R Z7341 u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4100,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1508,Z4979,Z1508,Z1508⟩,⟨Z2431,Z6557,Z2431,Z2431⟩,⟨Z3186,(R (R Z7662 u88 88) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z780 16),Z4364,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1623 16),Z5146,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2616,Z6730,Z2616,Z2616⟩,⟨Z3300,(R Z7744 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4640,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1899 101),Z5462,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2797,Z6930,Z2797,Z2797⟩,⟨Z3613,Z7849,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3666,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4726,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z1972 37),Z5725,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2854 u120 120),Z6991,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z3980 u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u91 Z1393 91),(R Z4821 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),(R Z6457 u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2979 121),Z7368,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z665,Z4164,Z665,Z665⟩,⟨Z1534,Z5064,Z1534,Z1534⟩,⟨(R u44 Z2452 44),(R Z6606 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3209,Z7688,Z3209,Z3209⟩⟩,⟨⟨(R u82 Z913 82),Z4470,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5215,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2662,(R Z6831 u104 104),Z2662,Z2662⟩,⟨Z3359,(R Z7772 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3749,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1203,(R Z4756 u8 8),Z1203,Z1203⟩,⟨(R u44 Z2118 44),Z5799,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u56 Z2872 56),(R Z7010 u104 104),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4011 u8 8) u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1425 91),(R Z4851 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2367,(R Z6484 u88 88),Z2367,Z2367⟩,⟨Z3093,Z7395,Z3093,Z3093⟩⟩,⟨⟨(R u74 Z702 74),Z4246,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1551,(R Z5092 u36 36),Z1551,Z1551⟩,⟨Z2541,Z6662,Z2541,Z2541⟩,⟨Z3257,(R Z7707 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u27 Z954 27),Z4532,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1813,Z5387,Z1813,Z1813⟩,⟨(R Z2698 u120 120),Z6855,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3446,Z7794,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z172,Z3823,Z172,Z172⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4773 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2175 44),Z6028,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2930 121),Z7033,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4048 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1495 u85 85),(R Z4882 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2404,Z6522,Z2404,Z2404⟩,⟨(R u121 Z3144 121),(R Z7648 u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 (R u7 Z733 7) 16),Z4316,(R u16 (R u7 Z733 7) 16),(R u16 (R u7 Z733 7) 16)⟩,⟨(R u91 Z1590 91),Z5116,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u82 Z2580 82),Z6710,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨(R u56 Z3278 56),Z7730,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z1014,(R Z4584 u36 36),Z1014,Z1014⟩,⟨(R u37 Z1885 37),Z5429,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2754 56),Z6881,(R u56 Z2754 56),(R u56 Z2754 56)⟩,⟨Z3525,(R Z7817 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3866,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1371 27),(R Z4801 u8 8),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2233 44),Z6098,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2947 57),Z7347,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4116,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1512,Z4988,Z1512,Z1512⟩,⟨Z2435,Z6562,Z2435,Z2435⟩,⟨Z3193,(R (R Z7666 u88 88) u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u16 Z787 16),(R Z4384 u36 36),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1645,(R Z5155 u36 36),Z1645,Z1645⟩,⟨Z2627,(R Z6771 u104 104),Z2627,Z2627⟩,⟨Z3309,Z7754,Z3309,Z3309⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4656,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1904 101),(R Z5470 u36 36),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2801 u120 120),(R Z6973 u88 88),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1154 7),(R Z4736 u8 8),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u101 Z1996 101),Z5750,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2858,Z6996,Z2858,Z2858⟩⟩,⟨⟨(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104),(R Z3988 u8 8),(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104),(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104)⟩,⟨(R u27 Z1397 27),(R (R Z4828 u8 8) u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),(R (R Z6461 u88 88) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7374 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z670,Z4184,Z670,Z670⟩,⟨Z1538,Z5072,Z1538,Z1538⟩,⟨Z2464,(R Z6614 u104 104),Z2464,Z2464⟩,⟨Z3233,Z7693,Z3233,Z3233⟩⟩,⟨⟨(R u82 Z920 82),Z4488,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1762 u66 66),(R Z5270 u36 36),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2677,Z6837,Z2677,Z2677⟩,⟨Z3376,Z7782,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 Z1210 56),(R Z4760 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 Z2131 44),Z5854,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u56 Z2876 56),(R Z7014 u104 104),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u74 Z495 74),(R Z4018 u8 8),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1429 91),(R Z4857 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2376,(R Z6490 u88 88),Z2376,Z2376⟩,⟨(R Z3101 u108 108),(R Z7634 u88 88),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z706,Z4264,Z706,Z706⟩,⟨(R u27 Z1558 27),Z5099,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2563 u18 18),Z6672,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3264,(R Z7711 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u91 Z971 91),Z4546,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1847,Z5401,Z1847,Z1847⟩,⟨(R u37 Z2708 37),(R Z6860 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3470,(R Z7805 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z176,Z3829,Z176,Z176⟩,⟨(R Z1330 u10 10),(R Z4781 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2211,(R Z6056 u88 88),Z2211,Z2211⟩,⟨(R u121 Z2934 121),(R Z7332 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4064,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1500,(R Z4887 u8 8),Z1500,Z1500⟩,⟨Z2414,Z6532,Z2414,Z2414⟩,⟨Z3158,(R (R Z7652 u88 88) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z766,Z4328,Z766,Z766⟩,⟨(R u91 Z1597 91),Z5127,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2584,Z6720,Z2584,Z2584⟩,⟨(R u56 Z3282 56),Z7735,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z1025,Z4600,Z1025,Z1025⟩,⟨(R u101 Z1891 101),Z5436,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2764 56),Z6921,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3566,Z7836,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3875,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1380 91),(R Z4806 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2242 44),Z6249,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2951 57),Z7351,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z621,Z4130,Z621,Z621⟩,⟨Z1516,(R Z5013 u36 36),Z1516,Z1516⟩,⟨(R u16 Z2439 16),(R Z6570 u104 104),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3197,(R Z7676 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z796 16),Z4420,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5164,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2642,(R Z6818 u88 88),Z2642,Z2642⟩,⟨(R Z3315 u120 120),Z7758,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u21 Z1099 21),Z4668,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1939 101),Z5587,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2805 u120 120),(R Z6978 u88 88),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1110,Z4688,Z1110,Z1110⟩,⟨(R u37 Z1959 37),Z5606,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2813 56),Z6983,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R Z294 u66 66),Z3882,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u91 Z1385 91),(R Z4814 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2285 37),Z6286,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2956 57),Z7358,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4148,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1521,Z5026,Z1521,Z1521⟩,⟨(R u16 Z2444 16),Z6584,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3202,(R Z7681 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4436,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5177,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2649,(R Z6824 u88 88),Z2649,Z2649⟩,⟨Z3326,Z7763,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1167 7),(R Z4744 u8 8),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u121 Z2096 121),(R Z5771 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2865 56),(R Z7001 u104 104),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3998 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1402 27),(R Z4836 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2342,(R Z6470 u88 88),Z2342,Z2342⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7385,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z679,Z4210,Z679,Z679⟩,⟨Z1543,Z5082,Z1543,Z1543⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z6620 u104 104),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3240,Z7699,Z3240,Z3240⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4508,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R Z1789 u36 36),(R Z5317 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2688,Z6845,Z2688,Z2688⟩,⟨Z3385,Z7787,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3778,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1222 u8 8),(R Z4766 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2160,(R Z5984 u88 88),Z2160,Z2160⟩,⟨(R u56 Z2881 56),Z7025,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4028 u8 8),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u21 Z1467 21),(R (R Z4862 u8 8) u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2381,Z6498,Z2381,Z2381⟩,⟨(R u57 Z3112 57),(R Z7640 u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z717,Z4284,Z717,Z717⟩,⟨(R u27 Z1570 27),(R Z5105 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2570,Z6693,Z2570,Z2570⟩,⟨Z3270,Z7722,Z3270,Z3270⟩⟩,⟨⟨(R u91 Z982 91),(R Z4560 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5415,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u101 Z2729 101),Z6872,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3509,(R Z7810 u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z187,Z3854,Z187,Z187⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4788 u8 8),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R Z2221 u108 108),(R Z6070 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2939 121),(R Z7338 u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4088,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1505,(R Z4903 u8 8),Z1505,Z1505⟩,⟨Z2427,Z6552,Z2427,Z2427⟩,⟨Z3181,(R Z7658 u88 88),Z3181,Z3181⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4352,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u16 Z1620 16),Z5135,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2594,Z6727,Z2594,Z2594⟩,⟨Z3294,Z7740,Z3294,Z3294⟩⟩,⟨⟨(R Z1040 u88 88),Z4624,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1896 101),Z5452,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2784,Z6927,Z2784,Z2784⟩,⟨Z3579,Z7843,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1139 82),Z4708,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1969 37),Z5661,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2849,Z6988,Z2849,Z2849⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R Z3974 u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u91 Z1390 91),(R Z4818 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),(R Z6452 u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2976 121),(R Z7362 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z645,Z4156,Z645,Z645⟩,⟨Z1530,Z5059,Z1530,Z1530⟩,⟨Z2449,Z6596,Z2449,Z2449⟩,⟨Z3206,(R Z7685 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z872 65),Z4460,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1712,Z5184,Z1712,Z1712⟩,⟨Z2656,(R Z6828 u88 88),Z2656,Z2656⟩,⟨Z3352,Z7767,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R Z4753 u8 8),(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u121 Z2109 121),(R Z5780 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2869 56),Z7006,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4006 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1422 91),(R Z4847 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2351 u38 38),(R Z6478 u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u44 Z3069 44),Z7392,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u16 Z686 16),Z4228,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1547,Z5089,Z1547,Z1547⟩,⟨(R u121 Z2525 121),(R Z6628 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3247,Z7703,Z3247,Z3247⟩⟩,⟨⟨Z936,Z4524,Z936,Z936⟩,⟨Z1801,(R Z5379 u36 36),Z1801,Z1801⟩,⟨(R Z2695 u120 120),Z6852,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3401,Z7791,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3786,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4770 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2164 u108 108),Z6008,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2916 57),Z7030,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z4042 u8 8),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1483,(R (R Z4867 u8 8) u36 36),Z1483,Z1483⟩,⟨Z2392,Z6512,Z2392,Z2392⟩,⟨(R u121 Z3137 121),(R (R Z7644 u88 88) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4304,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1584 91),Z5112,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u82 Z2577 82),Z6701,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3274,Z7726,Z3274,Z3274⟩⟩,⟨⟨(R Z1011 u18 18),(R Z4578 u36 36),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5420,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u101 Z2740 101),Z6877,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3517,(R Z7814 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3861,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z4796 u8 8),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u44 Z2227 44),Z6090,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2944 121),(R Z7342 u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4104,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1509,Z4980,Z1509,Z1509⟩,⟨Z2432,Z6558,Z2432,Z2432⟩,⟨Z3187,(R (R Z7663 u88 88) u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u16 Z781 16),Z4368,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1626 16),(R Z5150 u36 36),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2621,(R Z6767 u88 88),Z2621,Z2621⟩,⟨Z3302,(R Z7745 u104 104),Z3302,Z3302⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4644,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1901 101),(R Z5466 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2798,Z6931,Z2798,Z2798⟩,⟨Z3614,Z7850,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,Z4728,Z1148,Z1148⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5735,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R Z2855 u120 120),Z6992,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),(R Z3982 u8 8),(R (R (R Z400 u71 71) u80 80) u88 88),(R (R (R Z400 u71 71) u80 80) u88 88)⟩,⟨Z1394,(R Z4823 u8 8),Z1394,Z1394⟩,⟨(R u101 Z2316 101),(R Z6458 u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2980 121),(R Z7371 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z666,Z4178,Z666,Z666⟩,⟨Z1535,Z5065,Z1535,Z1535⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z6608 u104 104),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3210,(R Z7689 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u82 Z914 82),Z4472,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1752,(R Z5237 u36 36),Z1752,Z1752⟩,⟨(R u56 Z2665 56),Z6833,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3372,(R Z7773 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3750,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u56 Z1205 56),(R Z4757 u8 8),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u44 Z2119 44),Z5820,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u56 Z2873 56),(R Z7011 u104 104),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4012 u8 8) u36 36),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1426 91),(R Z4852 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2368,(R Z6485 u88 88),Z2368,Z2368⟩,⟨Z3096,Z7396,Z3096,Z3096⟩⟩,⟨⟨(R u74 Z703 74),Z4250,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1552,Z5093,Z1552,Z1552⟩,⟨Z2547,Z6665,Z2547,Z2547⟩,⟨Z3259,(R Z7708 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z964 91),Z4536,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1814,Z5390,Z1814,Z1814⟩,⟨(R Z2699 u120 120),(R Z6857 u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3447,Z7795,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z173,Z3826,Z173,Z173⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4774 u8 8) u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2179 44),Z6038,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2931 121),Z7034,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4052,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1496,(R Z4883 u8 8),Z1496,Z1496⟩,⟨Z2406,Z6524,Z2406,Z2406⟩,⟨(R u121 Z3149 121),(R Z7649 u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4320,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u91 Z1591 91),(R Z5117 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2581,Z6712,Z2581,Z2581⟩,⟨(R u56 Z3279 56),Z7731,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R Z1015 u18 18),(R Z4588 u36 36),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5431,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 Z2755 56),Z6882,(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3545,Z7833,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u27 Z1377 27),(R Z4802 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2235 44),Z6100,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2948 57),Z7348,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4120,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1513,Z4991,Z1513,Z1513⟩,⟨(R u44 Z2436 44),Z6564,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3194,(R Z7673 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u16 Z789 16),Z4404,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5158,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2632,Z6773,Z2632,Z2632⟩,⟨(R Z3311 u120 120),Z7755,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z1095,Z4662,Z1095,Z1095⟩,⟨(R u101 Z1936 101),Z5491,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2802 u120 120),(R (R Z6974 u88 88) u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1158 7),(R Z4737 u8 8),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u101 Z1998 101),Z5751,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2860 56),Z6997,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104),(R Z3990 u8 8),(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104),(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104)⟩,⟨(R u27 Z1398 27),(R Z4829 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,(R (R Z6462 u88 88) u104 104),Z2325,Z2325⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7375 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z671,Z4188,Z671,Z671⟩,⟨Z1539,Z5073,Z1539,Z1539⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6616 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3234,Z7694,Z3234,Z3234⟩⟩,⟨⟨(R u82 Z922 82),Z4492,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1763 u66 66),Z5295,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2681,Z6838,Z2681,Z2681⟩,⟨Z3378,Z7783,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1212,(R Z4761 u8 8),Z1212,Z1212⟩,⟨Z2134,Z5872,Z2134,Z2134⟩,⟨(R u56 Z2877 56),(R Z7015 u104 104),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4020 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1430 91),(R Z4858 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2377,(R Z6491 u88 88),Z2377,Z2377⟩,⟨(R Z3102 u108 108),(R (R Z7635 u88 88) u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z707,Z4268,Z707,Z707⟩,⟨(R u27 Z1559 27),Z5100,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2564 u18 18),Z6674,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3265,Z7718,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z973 91),Z4548,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1848,Z5402,Z1848,Z1848⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6861 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3471,(R Z7806 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z177,Z3830,Z177,Z177⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4782 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2214,Z6058,Z2214,Z2214⟩,⟨(R u121 Z2935 121),(R Z7333 u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4072,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1501,(R Z4888 u8 8),Z1501,Z1501⟩,⟨Z2415,Z6536,Z2415,Z2415⟩,⟨Z3176,(R Z7654 u88 88),Z3176,Z3176⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z4332 u36 36),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u91 Z1598 91),(R Z5128 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2585 82),Z6722,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3283,Z7736,Z3283,Z3283⟩⟩,⟨⟨(R u82 Z1029 82),Z4604,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1892 101),Z5441,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2766 56),Z6922,(R u56 Z2766 56),(R u56 Z2766 56)⟩,⟨Z3568,Z7837,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3876,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1381 91),(R Z4807 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6250,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2952 57),Z7352,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z622,Z4132,Z622,Z622⟩,⟨Z1517,(R Z5014 u36 36),Z1517,Z1517⟩,⟨(R u44 Z2440 44),(R Z6572 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3198,(R Z7677 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4422,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5165,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2644,(R Z6819 u88 88),Z2644,Z2644⟩,⟨(R Z3316 u120 120),Z7759,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u21 Z1103 21),Z4670,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1940 101),Z5591,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2806,(R Z6979 u88 88),Z2806,Z2806⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40027 ok40027)
