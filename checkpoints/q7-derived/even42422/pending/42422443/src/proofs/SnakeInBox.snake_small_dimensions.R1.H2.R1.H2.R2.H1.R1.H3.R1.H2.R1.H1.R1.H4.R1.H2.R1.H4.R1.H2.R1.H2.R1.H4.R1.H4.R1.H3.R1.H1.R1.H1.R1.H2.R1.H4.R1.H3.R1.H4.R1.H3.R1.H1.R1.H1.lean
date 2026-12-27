import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s29750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 7449485359) (lf 138554572243056) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 990906279244038224) (lf 14698586323) (lf 14698586323)) (lf 2023603)) (node (node (lf 86871016292486) (lf 864783496760524840) (lf 86871016292486) (lf 86871016292486)) (node (lf 1564857) (lf 1080958479173025822) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 999906878543347780) (lf 16846151899) (lf 16846151899)) (lf 114852675792889672121417788)) (node (node (lf 1253513) (lf 126453166162016) (lf 1253513) (lf 1253513)) (node (lf 106115557138605) (lf 8855301948771138011194) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443547845) (lf 7231970434992514236436) (lf 16443547845) (lf 16443547845)) (lf 141304358969585)) (node (node (lf 12953297049) (lf 13423181896) (lf 12953297049) (lf 12953297049)) (node (lf 1026932878649892996) (lf 129751499767859) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9298226494919463764140) (lf 9445723854422925869104) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3350935))) (node (node (node (lf 1335431) (lf 11677491246) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 7379454319987958022172) (lf 1450033) (lf 1450033)) (node (lf 121510330785941) (lf 1153057310265835630) (lf 121510330785941) (lf 121510330785941)) (lf 7852564565)) (node (node (lf 46732801155093) (lf 810743599766863918) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639465) (lf 7822257249148155150376) (lf 3825639465) (lf 3825639465)) (node (lf 12839492372788973043740) (lf 1071986462813962348) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664395965)) (node (node (lf 120407194820755) (lf 85772107743256) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362592287) (lf 9372062987713613070400) (lf 4362592287) (lf 4362592287)) (node (lf 6912811049) (lf 8191345242015231868948) (lf 6912811049) (lf 6912811049)) (lf 3514795)) (node (node (lf 12148121769) (lf 105565196386356) (lf 12148121769) (lf 12148121769)) (node (lf 13490495625) (lf 1062947927880466446) (lf 13490495625) (lf 13490495625)) (node (lf 1144046262788341934) (lf 9445795918614033694780) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3260747))) (node (node (node (lf 1543626759) (lf 83572212629528) (lf 1543626759) (lf 1543626759)) (node (lf 132504104607913) (lf 8855247889082935050268) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761491) (lf 936830095480979476) (lf 1761491) (lf 1761491)) (lf 974951)) (node (node (lf 7822230220957683957892) (lf 1144013270727770164) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622809) (lf 837768498280611892) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701855) (lf 8191147080333092323342) (lf 69825498701855) (lf 69825498701855)) (lf 140204578824415)) (node (node (lf 51131384569877) (lf 126454307012636) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 1135043453861691488) (lf 1581121) (lf 1581121)) (node (lf 909419) (lf 9445579727140221845530) (lf 909419) (lf 909419)) (lf 3408153)) (node (node (lf 3154452519) (lf 125357211287616) (lf 3154452519) (lf 3154452519)) (node (lf 1679499) (lf 806241100657721370) (lf 1679499) (lf 1679499)) (node (lf 70926084186161) (lf 8707863116264642429008) (lf 70926084186161) (lf 70926084186161)) (lf 3162463))) (node (node (node (lf 900812293645844612) (lf 1080949679992627228) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11363716797751741530132) (lf 1116978477548699676) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 136353804878024) (lf 882802293115224112) (lf 136353804878024) (lf 136353804878024)) (lf 16980599019)) (node (node (lf 1253401) (lf 1144019867797536832) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 136350985551968) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313297) (lf 9445669792535699652622) (lf 70925010313297) (lf 70925010313297)) (lf 70927023743073)) (node (node (lf 10551960982613777399830) (lf 98967321215016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559293) (lf 98416223911956) (lf 17248559293) (lf 17248559293)) (node (lf 139104127639781) (lf 8707709976285125509168) (lf 139104127639781) (lf 139104127639781)) (lf 3178801)) (node (node (lf 12416589993) (lf 131955757547606) (lf 12416589993) (lf 12416589993)) (node (lf 7449731087) (lf 1062947930162167856) (lf 7449731087) (lf 7449731087)) (lf 1153054011731837136) (lf 3162479)))) (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 131403519221927) (lf 139654889193596) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569875) (lf 1062963873282097232) (lf 14698569875) (lf 14698569875)) (lf 1859795)) (node (node (lf 1204243) (lf 95669055479854) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 783720904437121064) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 990906276358357072) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224768189)) (node (node (lf 50029859676187) (lf 138547794247776) (lf 50029859676187) (lf 50029859676187)) (node (lf 139101174472877) (lf 1080966172667281466) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504007335) (lf 9445579723841686962196) (lf 15504007335) (lf 15504007335)) (lf 141304224751809)) (node (node (lf 12886196380) (lf 15302230116) (lf 12886196380) (lf 12886196380)) (node (lf 14430052487) (lf 130853897306222) (lf 14430052487) (lf 14430052487)) (node (lf 110620845065368920025317422) (lf 9445795912016963928112) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3522881))) (node (node (node (lf 729663413244969092) (lf 13422911560) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 62126769446953) (lf 9150341751067296202780) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832803989) (lf 846754804398522382) (lf 14832803989) (lf 14832803989)) (lf 16712114405)) (node (node (lf 99516071190675) (lf 963865987097739310) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120705081) (lf 8855337967672552390696) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 7231790287708884205582) (lf 139103053717661) (lf 139103053717661)) (lf 9445872513900345000124)) (node (node (lf 8043618172539944263818) (lf 138548666662936) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341855) (lf 8855464086054305038408) (lf 8523341855) (lf 8523341855)) (node (lf 8121000009) (lf 9445732846229017837588) (lf 8121000009) (lf 8121000009)) (lf 3195149)) (node (node (lf 15369412777) (lf 138550545711156) (lf 15369412777) (lf 15369412777)) (node (lf 14027399365) (lf 806229005626982420) (lf 14027399365) (lf 14027399365)) (node (lf 70926084202605) (lf 8707800059272789360708) (lf 70926084202605) (lf 70926084202605)) (lf 3211601))) (node (node (node (lf 11208302727) (lf 1143997877564981272) (lf 11208302727) (lf 11208302727)) (node (lf 1080969475564880044) (lf 9297996768450533867548) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14967038163) (lf 1071938084302340116) (lf 14967038163) (lf 14967038163)) (lf 2023655)) (node (node (lf 5838675991) (lf 102263910301754) (lf 5838675991) (lf 5838675991)) (node (lf 8254890043) (lf 1135009372222488634) (lf 8254890043) (lf 8254890043)) (node (lf 105784551419033653416149022) (lf 8117414147233648443406) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445881521099734106302)) (node (node (lf 12684861595) (lf 139648446742556) (lf 12684861595) (lf 12684861595)) (node (lf 11806492703664705601592) (lf 9150621013826612281444) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846266603) (lf 8707745992987516633114) (lf 16846266603) (lf 16846266603)) (lf 3162395)) (node (node (lf 11342766215) (lf 138551351017536) (lf 11342766215) (lf 11342766215)) (node (lf 128657491853450) (lf 1112496870435356698) (lf 128657491853450) (lf 128657491853450)) (node (lf 7583965233) (lf 9445795929609149972560) (lf 7583965233) (lf 7583965233)) (lf 3342687))) (node (node (node (lf 1171595) (lf 94568604327966) (lf 1171595) (lf 1171595)) (node (lf 16443187381) (lf 9150611967044938924060) (lf 16443187381) (lf 16443187381)) (node (lf 136353804779672) (lf 1062946278210371632) (lf 136353804779672) (lf 136353804779672)) (lf 17114816731)) (node (node (lf 153935386189844) (lf 1144024265844047944) (lf 153935386189844) (lf 153935386189844)) (node (lf 68723570860085) (lf 1117018063457157220) (lf 68723570860085) (lf 68723570860085)) (node (lf 6913040483) (lf 8781650056275731136526) (lf 6913040483) (lf 6913040483)) (lf 70926889590881)) (node (node (lf 14966579355) (lf 117659019165736) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545776) (lf 98418102960176) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507057823917) (lf 8191237171017337569328) (lf 132507057823917) (lf 132507057823917)) (lf 3391797)) (node (node (lf 7181033507) (lf 15435874400) (lf 7181033507) (lf 7181033507)) (node (lf 1513271052884099144) (lf 999902483382517820) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 1153054011731607728) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 3178881) (lf 548883) (lf 548883)) (node (lf 131403384938639) (lf 6420223625954293252120) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995510293) (lf 1153035865829670992) (lf 51132995510293) (lf 51132995510293)) (lf 2007157)) (node (node (lf 14161191059) (lf 116559776407636) (lf 14161191059) (lf 14161191059)) (node (lf 1564823) (lf 6862972514117985091624) (lf 1564823) (lf 1564823)) (node (lf 68725718605853) (lf 1153035862943989840) (lf 68725718605853) (lf 68725718605853)) (lf 141304224719085)) (node (node (lf 10404369013426366930962) (lf 1135033559263707238) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 7084401006900703232156) (lf 1080969471202164800) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8121016421) (lf 8707745989688981749780) (lf 8121016421) (lf 8121016421)) (lf 1157564759124410560)) (node (node (lf 1368227) (lf 17047060606) (lf 1368227) (lf 1368227)) (node (lf 14362935430) (lf 806225706689396750) (lf 14362935430) (lf 14362935430)) (node (lf 140203907735783) (lf 9445615774628938547260) (lf 140203907735783) (lf 140203907735783)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 16644137080) (lf 4630683653) (lf 4630683653)) (node (lf 1369155863667154984) (lf 954857689472204828) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 134705007206597) (lf 999877191729397774) (lf 134705007206597) (lf 134705007206597)) (lf 16980549845)) (node (node (lf 117108525703317) (lf 900818890849321012) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622761) (lf 8486529186987256873000) (lf 12416622761) (lf 12416622761)) (node (lf 1135028616763637916) (lf 8781316789903305113614) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 2089087)) (node (node (lf 1946378261) (lf 98966515908636) (lf 1946378261) (lf 1946378261)) (node (lf 17114341567) (lf 9150666034429723279432) (lf 17114341567) (lf 17114341567)) (node (lf 8121098281) (lf 7231916395095520575514) (lf 8121098281) (lf 8121098281)) (lf 3326221)) (node (node (lf 15369347205) (lf 117660227125306) (lf 15369347205) (lf 15369347205)) (node (lf 745551) (lf 936847138716516372) (lf 745551) (lf 745551)) (node (lf 7584211025) (lf 8707854102468317904964) (lf 7584211025) (lf 7584211025)) (lf 3342673))) (node (node (node (lf 1171591) (lf 810733704162213916) (lf 1171591) (lf 1171591)) (node (lf 483379) (lf 9298023790048298139676) (lf 483379) (lf 483379)) (node (lf 14430150809) (lf 882790198487318554) (lf 14430150809) (lf 14430150809)) (lf 16712114361)) (node (node (lf 10671562903) (lf 954868683447631936) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393243) (lf 1135012670757371968) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 7674728318260832927758) (lf 140202699579551) (lf 140202699579551)) (lf 2105473)) (node (node (lf 121508719730843) (lf 109961766567966) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575613) (lf 9372081021903331885156) (lf 12953575613) (lf 12953575613)) (node (lf 68726792478821) (lf 8191291202118238208026) (lf 68726792478821) (lf 68726792478821)) (lf 3326235)) (node (node (lf 11745419399) (lf 131954818023496) (lf 11745419399) (lf 11745419399)) (node (lf 14832738501) (lf 1112510064575086618) (lf 14832738501) (lf 14832738501)) (node (lf 132507192107185) (lf 8781713149551467921500) (lf 132507192107185) (lf 132507192107185)) (lf 3514795))) (node (node (node (lf 2195484) (lf 1035914785042776094) (lf 2195484) (lf 2195484)) (node (lf 16443154581) (lf 9298239962830412316700) (lf 16443154581) (lf 16443154581)) (node (lf 6241869851) (lf 936852085713535036) (lf 6241869851) (lf 6241869851)) (lf 9372081034554964132026)) (node (node (lf 1253527) (lf 1135023663659057236) (lf 1253527) (lf 1253527)) (node (lf 68723839311901) (lf 1144046258291196016) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504007331) (lf 7674539170375017906196) (lf 15504007331) (lf 15504007331)) (lf 70926889394241)) (node (node (lf 14966579343) (lf 131952670539816) (lf 14966579343) (lf 14966579343)) (node (lf 11953868501719538221060) (lf 107764153122884) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139104127590605) (lf 8117504237917893689392) (lf 139104127590605) (lf 139104127590605)) (lf 3359031)) (node (node (lf 163834346553378) (lf 17046683744) (lf 163834346553378) (lf 163834346553378)) (node (lf 131955422757064) (lf 936856486645727300) (lf 131955422757064) (lf 131955422757064)) (lf 1007699) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 11275427880) (lf 1204357) (lf 1204357)) (node (lf 1071953480082833550) (lf 7895918118056491204636) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832804051) (lf 1153057309057876060) (lf 14832804051) (lf 14832804051)) (lf 8121131061)) (node (node (lf 7748434236364146507923) (lf 131952938975299) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2023575) (lf 8412499016312405999656) (lf 2023575) (lf 2023575)) (node (lf 68725718556701) (lf 1153042460013756508) (lf 68725718556701) (lf 68725718556701)) (lf 141304224653501)) (node (node (lf 102814874558611) (lf 1144046256076603504) (lf 102814874558611) (lf 102814874558611)) (node (lf 9298010295745849426076) (lf 9150666030031676768320) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7584145481) (lf 8191291198819703324692) (lf 7584145481) (lf 7584145481)) (lf 3252619)) (node (node (lf 15369314467) (lf 131953073193006) (lf 15369314467) (lf 15369314467)) (node (lf 5436416069) (lf 882803942785318926) (lf 5436416069) (lf 5436416069)) (node (lf 140203773452463) (lf 9445723861019995635772) (lf 140203773452463) (lf 140203773452463)) (lf 3375433))) (node (node (node (lf 1220741) (lf 864774700667502616) (lf 1220741) (lf 1220741)) (node (lf 132504104607919) (lf 1135001674567352348) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 693635715602530324) (lf 1761367) (lf 1761367)) (lf 16443416757)) (node (node (lf 6641530511650192507012) (lf 1035926879670681652) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 9150620980841263448104) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701915) (lf 6936768483318561112078) (lf 69825498701915) (lf 69825498701915)) (lf 141304358985951)) (node (node (lf 6241361947) (lf 116558702215196) (lf 6241361947) (lf 6241361947)) (node (lf 12819226783) (lf 1144039658134208608) (lf 12819226783) (lf 12819226783)) (node (lf 7449976939) (lf 9445525683944693301274) (lf 7449976939) (lf 7449976939)) (lf 3326223)) (node (node (lf 1026915284316078212) (lf 138550948364346) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 876635) (lf 1071955127537877012) (lf 876635) (lf 876635)) (node (lf 8657969261) (lf 9445795923012080205892) (lf 8657969261) (lf 8657969261)) (lf 3195229))) (node (node (node (lf 92919001325701) (lf 900805696709787676) (lf 92919001325701) (lf 92919001325701)) (node (lf 1466515) (lf 9298113862040845713436) (lf 1466515) (lf 1466515)) (node (lf 16711852233) (lf 1062934183582466074) (lf 16711852233) (lf 16711852233)) (lf 8523849851)) (node (node (lf 10671546503) (lf 1035933476740448320) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150620029082) (lf 117659287683158) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139652943757470) (lf 8781532962685419290638) (lf 139652943757470) (lf 139652943757470)) (lf 70927023841345)) (node (node (lf 121508719730837) (lf 138549069316126) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559225) (lf 9372081028500401651824) (lf 12953559225) (lf 12953559225)) (node (lf 1639378441399517284) (lf 8707854079378573721626) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162411)) (node (node (lf 1384489) (lf 14227865684) (lf 1384489) (lf 1384489)) (node (lf 7449747535) (lf 882803945067020336) (lf 7449747535) (lf 7449747535)) (lf 141303419347153) (lf 3244397))) (node (node (node (lf 1216014782356905990) (lf 1144001176099864606) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 417815) (lf 9372080982320913285148) (lf 417815) (lf 417815)) (node (lf 14832853203) (lf 1071960074534895676) (lf 14832853203) (lf 14832853203)) (lf 70926889361469)) (node (node (lf 101715094446217) (lf 1080981567642140758) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557187765) (lf 900815589428756526) (lf 106115557187765) (lf 106115557187765)) (node (lf 15906676963) (lf 7674638249566820237332) (lf 15906676963) (lf 15906676963)) (lf 70926084087873)) (node (node (lf 8191210140077751713934) (lf 11678351406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377215173) (lf 120958292656220) (lf 125908377215173) (lf 125908377215173)) (node (lf 9298240007368016167116) (lf 9445669811227397324848) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506491)) (node (node (lf 15906349229) (lf 138553766936676) (lf 15906349229) (lf 15906349229)) (node (lf 16107839688) (lf 999906881429028932) (lf 16107839688) (lf 16107839688)) (lf 2007267) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 61026184060943) (lf 139654083887216) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 999913478498795600) (lf 14295916691) (lf 14295916691)) (lf 2056419)) (node (node (lf 95667109314694) (lf 954855489308098600) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515687) (lf 1144008873956327454) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 1062957273326649412) (lf 14967070875) (lf 14967070875)) (lf 114852675792886373586534460)) (node (node (lf 1515673) (lf 131950724382816) (lf 1515673) (lf 1515673)) (node (lf 106115557138589) (lf 8412670162993851039802) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099008066820260036) (lf 8117414150532183326740) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141304358969537)) (node (node (lf 105563720745112) (lf 14228488276) (lf 105563720745112) (lf 105563720745112)) (node (lf 1026937276696404100) (lf 129754385678444) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9298240007367613317292) (lf 8707863098672456384560) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3408193))) (node (node (node (lf 1204363) (lf 12080734260) (lf 1204363) (lf 1204363)) (node (lf 35737416622121) (lf 8412471988117571960860) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 666610819303374862) (lf 117112149942421) (lf 117112149942421)) (lf 7852564533)) (node (node (lf 46732801187861) (lf 837765197531136046) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 9371810772940340330536) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441811996) (lf 1153051256106778732) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139104127525053)) (node (node (lf 120409073901723) (lf 11543969816) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523358271) (lf 9372081002112122585152) (lf 8523358271) (lf 8523358271)) (node (lf 8121098341) (lf 8707854076080038838292) (lf 8121098341) (lf 8121098341)) (lf 3547567)) (node (node (lf 11611218053) (lf 109963242962996) (lf 11611218053) (lf 11611218053)) (node (lf 1712329) (lf 1071955127135223822) (lf 1712329) (lf 1712329)) (node (lf 1144045712696983726) (lf 9445804925813288452156) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3293515))) (node (node (node (lf 2617368583) (lf 1035911486507892760) (lf 2617368583) (lf 2617368583)) (node (lf 864788446912544936) (lf 9150395794262824747036) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1827031) (lf 990873291009523732) (lf 1827031) (lf 1827031)) (lf 974935)) (node (node (lf 7822230220957885309060) (lf 900822189384204346) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9150449853405299277976) (lf 864790096044884020) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825364451359) (lf 8707655914397899292686) (lf 69825364451359) (lf 69825364451359)) (lf 140204578824383)) (node (node (lf 6241624093) (lf 131951865233436) (lf 6241624093) (lf 6241624093)) (node (lf 35738222010417) (lf 1144050653250650208) (lf 35738222010417) (lf 35738222010417)) (node (lf 876643) (lf 7674728324857902694426) (lf 876643) (lf 876643)) (lf 3424537)) (node (node (lf 6912548903) (lf 126456722931776) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 846775146571595802) (lf 1925339) (lf 1925339)) (node (lf 62129722499121) (lf 8781650092559614853200) (lf 62129722499121) (lf 62129722499121)) (lf 3211615))) (node (node (node (lf 7379454317793297612932) (lf 1116978478823964700) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12685090997) (lf 1134992876326617116) (lf 12685090997) (lf 12685090997)) (node (lf 117661972889752) (lf 936845488643768368) (lf 117661972889752) (lf 117661972889752)) (lf 16980599003)) (node (node (lf 153933305790484) (lf 963880280748900424) (lf 153933305790484) (lf 153933305790484)) (node (lf 35738222026781) (lf 138550008840288) (lf 35738222026781) (lf 35738222026781)) (node (lf 1585320401457348688) (lf 8191345238716696985614) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 70927023743041)) (node (node (lf 10671579287) (lf 102265856147496) (lf 10671579287) (lf 10671579287)) (node (lf 12953526449) (lf 81372988235796) (lf 12953526449) (lf 12953526449)) (node (lf 130307900350637) (lf 9445579739234849751088) (lf 130307900350637) (lf 130307900350637)) (lf 3211569)) (node (node (lf 11879653513) (lf 136353804124246) (lf 11879653513) (lf 11879653513)) (node (lf 1712209) (lf 1153019922709741616) (lf 1712209) (lf 1712209)) (lf 1153054011731837104) (lf 3211631)))) (node (node (node (node (lf 286727) (lf 3359103) (lf 286727) (lf 286727)) (node (lf 105015240155279) (lf 774704908015468568) (lf 105015240155279) (lf 105015240155279)) (node (lf 981902380739747986) (lf 1062963869255565392) (lf 981902380739747986) (lf 981902380739747986)) (lf 1859763)) (node (node (lf 1812111379) (lf 98967590363188) (lf 1812111379) (lf 1812111379)) (node (lf 1466535) (lf 1026915284315570216) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 999913475613114448) (lf 1810525) (lf 1810525)) (lf 139105067180253)) (node (node (lf 50031738724379) (lf 139647305891936) (lf 50031738724379) (lf 50031738724379)) (node (lf 139101174472861) (lf 9150611983537613340730) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911015) (lf 7674728321559367811092) (lf 16040911015) (lf 16040911015)) (lf 141303956250817)) (node (node (lf 12886196376) (lf 16107536496) (lf 12886196376) (lf 12886196376)) (node (lf 15503794311) (lf 135805659054190) (lf 15503794311) (lf 15503794311)) (node (lf 110621361578709332567638062) (lf 8117450201319434911804) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3547567))) (node (node (node (lf 1089541) (lf 1138784) (lf 1089541) (lf 1089541)) (node (lf 1369129474381430824) (lf 810742501396086812) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16443416773) (lf 882783601417551886) (lf 16443416773) (lf 16443416773)) (lf 16712114389)) (node (node (lf 99516339626131) (lf 95666840535086) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639529) (lf 9150485872852442087464) (lf 8120639529) (lf 8120639529)) (node (lf 1135028616763703500) (lf 8117234003248553295886) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 9445872513899808129212)) (node (node (lf 8043618171440365453450) (lf 86871887822876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575611) (lf 9150611991234194735176) (lf 12953575611) (lf 12953575611)) (node (lf 8120999977) (lf 9445795896623801139220) (lf 8120999977) (lf 8120999977)) (lf 3244301)) (node (node (lf 15369314437) (lf 139650057355316) (lf 15369314437) (lf 15369314437)) (node (lf 114912455598217) (lf 806241100255068180) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856946257) (lf 8781587035567761784900) (lf 62129856946257) (lf 62129856946257)) (lf 3244369))) (node (node (node (lf 1122439) (lf 711654507528044572) (lf 1122439) (lf 1122439)) (node (lf 1080969475564880040) (lf 864776896805077020) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14967038103) (lf 1153002877595156500) (lf 14967038103) (lf 14967038103)) (lf 2023639)) (node (node (lf 2080563207) (lf 1116994971498381370) (lf 2080563207) (lf 2080563207)) (node (lf 94905178124558541550665754) (lf 105564659777600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664121374) (lf 8191201123528620867598) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445881521099733975230)) (node (node (lf 14832345243) (lf 92369580261406) (lf 14832345243) (lf 14832345243)) (node (lf 11806492703664705601584) (lf 9150666049822886068324) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16040943843) (lf 8781532969282489057306) (lf 16040943843) (lf 16040943843)) (lf 3195163)) (node (node (lf 15503532199) (lf 139650862661696) (lf 15503532199) (lf 15503532199)) (node (lf 14027432133) (lf 936847139119169562) (lf 14027432133) (lf 14027432133)) (node (lf 70926083956785) (lf 9445804936808404729936) (lf 70926083956785) (lf 70926083956785)) (lf 3375457))) (node (node (node (lf 1269899) (lf 864777999202385950) (lf 1269899) (lf 1269899)) (node (lf 12685058197) (lf 8855473069064303984668) (lf 12685058197) (lf 12685058197)) (node (lf 136353670561944) (lf 1071953477465129008) (lf 136353670561944) (lf 136353670561944)) (lf 17114816699)) (node (node (lf 10268893333) (lf 963886877818667092) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860061) (lf 1117019162968784998) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504023779) (lf 9445732842930482954254) (lf 15504023779) (lf 15504023779)) (lf 70926889590849)) (node (node (lf 10671546511) (lf 11275075624) (lf 10671546511) (lf 10671546511)) (node (lf 565315) (lf 135801498304560) (lf 565315) (lf 565315)) (node (lf 139104396091597) (lf 8707746005082144538672) (lf 139104396091597) (lf 139104396091597)) (lf 3424565)) (node (node (lf 163831125229602) (lf 16107044960) (lf 163831125229602) (lf 163831125229602)) (node (lf 1513271053890756686) (lf 1112511166368432188) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1153054011597390000) (lf 3359091)))) (node (node (node (node (lf 548899) (lf 10201686040) (lf 548899) (lf 548899)) (node (lf 131404458745999) (lf 900814493675225112) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327672045589) (lf 1153057308252569680) (lf 64327672045589) (lf 64327672045589)) (lf 8389599349)) (node (node (lf 10403111059) (lf 11543863392) (lf 10403111059) (lf 10403111059)) (node (lf 2023615) (lf 7084333443002902364200) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 999920072682881116) (lf 68725987057749) (lf 68725987057749)) (lf 141304224719069)) (node (node (lf 87421711769747) (lf 1117024658312331376) (lf 87421711769747) (lf 87421711769747)) (node (lf 9298023808194401697964) (lf 1116998268757999680) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913040457) (lf 8781532965983954173972) (lf 6913040457) (lf 6913040457)) (lf 1157564759124345024)) (node (node (lf 1859747) (lf 102266258800686) (lf 1859747) (lf 1859747)) (node (lf 15436677254) (lf 806229005224329230) (lf 15436677254) (lf 15436677254)) (node (lf 132507192058031) (lf 9445669817824467091516) (lf 132507192058031) (lf 132507192058031)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 16912572540) (lf 10000343173) (lf 10000343173)) (node (lf 132503030849709) (lf 94568469757980) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330671253) (lf 1062927586512699406) (lf 121510330671253) (lf 121510330671253)) (lf 16980549813)) (node (node (lf 99516071190661) (lf 963869285632622644) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 8855464068462118993960) (lf 12416622745) (lf 12416622745)) (node (lf 9298154428528259072156) (lf 6493947546356924235790) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023726687)) (node (node (lf 33537051025429) (lf 102265050841116) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325103) (lf 1080980466318442580) (lf 12819325103) (lf 12819325103)) (node (lf 7583899689) (lf 7674638252865355120666) (lf 7583899689) (lf 7583899689)) (lf 3162383)) (node (node (lf 15369412741) (lf 12483035194) (lf 15369412741) (lf 15369412741)) (node (lf 876623) (lf 990890334245060628) (lf 876623) (lf 876623)) (node (lf 7584210993) (lf 9445723865418042146884) (lf 7584210993) (lf 7584210993)) (lf 3539285))) (node (node (node (lf 1237127) (lf 837755301926486044) (lf 1237127) (lf 1237127)) (node (lf 1482931) (lf 9371810766343270563868) (lf 1482931) (lf 1482931)) (node (lf 16711868617) (lf 936833394015862810) (lf 16711868617) (lf 16711868617)) (lf 17249018041)) (node (node (lf 10268893319) (lf 963875882702389312) (lf 10268893319) (lf 10268893319)) (node (lf 138001528610971) (lf 1144019870012129344) (lf 138001528610971) (lf 138001528610971)) (node (lf 139652943790294) (lf 8117450176030667472910) (lf 139652943790294) (lf 139652943790294)) (lf 70927023841401)) (node (node (lf 12684861589) (lf 117658348077086) (lf 12684861589) (lf 12684861589)) (node (lf 12953575601) (lf 9150666050922397696102) (lf 12953575601) (lf 12953575601)) (node (lf 13429788193594314408036) (lf 8707800036183045177370) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490077)) (node (node (lf 15503581351) (lf 136352864600136) (lf 15503581351) (lf 15503581351)) (node (lf 15906480325) (lf 1112511164086730778) (lf 15906480325) (lf 15906480325)) (node (lf 141303419363537) (lf 9445795936206219739228) (lf 141303419363537) (lf 141303419363537)) (lf 3539297))) (node (node (node (lf 17985404932) (lf 1080950781316562974) (lf 17985404932) (lf 17985404932)) (node (lf 9002857885867424759956) (lf 9372026939125384740892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8255168603) (lf 990895281242079292) (lf 8255168603) (lf 8255168603)) (lf 2072701)) (node (node (lf 10268876937) (lf 1144030862913814612) (lf 10268876937) (lf 10268876937)) (node (lf 68723570810909) (lf 1135043457082949752) (lf 68723570810909) (lf 68723570810909)) (node (lf 1053968771944571042) (lf 8117261028144852451348) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 70926621089889)) (node (node (lf 14966841503) (lf 136350717116456) (lf 14966841503) (lf 14966841503)) (node (lf 11953940559313576148996) (lf 135802840481860) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104127590573) (lf 8191291214212866113584) (lf 139104127590573) (lf 139104127590573)) (lf 3408183)) (node (node (lf 12685025453) (lf 126459138850916) (lf 12685025453) (lf 12685025453)) (node (lf 14027423944) (lf 1112503470323793988) (lf 14027423944) (lf 14027423944)) (lf 111830139851395718072385586) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 1409163) (lf 1335429) (lf 1335429)) (node (lf 1071961176731410574) (lf 711654509474201628) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14295916741) (lf 1062971569863491678) (lf 14295916741) (lf 14295916741)) (lf 8389566565)) (node (node (lf 1220629) (lf 136350985707640) (lf 1220629) (lf 1220629)) (node (lf 9076653869361316282518) (lf 8486285992607378423848) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861204) (lf 1062971566977810526) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224522429)) (node (node (lf 120407060603027) (lf 1144046255204073539) (lf 120407060603027) (lf 120407060603027)) (node (lf 9298023808193998979228) (lf 9298239982621621616704) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7584145449) (lf 8707800032884510294036) (lf 7584145449) (lf 7584145449)) (lf 3318163)) (node (node (lf 12148121763) (lf 136351119769646) (lf 12148121763) (lf 12148121763)) (node (lf 180325276262468) (lf 936847138313863182) (lf 180325276262468) (lf 180325276262468)) (node (lf 1144046262788374758) (lf 8707863105269526151228) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3539273))) (node (node (node (lf 13221666949) (lf 900803497686532120) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766697) (lf 6862999529118679597084) (lf 106114751766697) (lf 106114751766697)) (node (lf 12618104422856248672278) (lf 792714907404861460) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9298276040562678857908)) (node (node (lf 7822122132367603810436) (lf 1080962875944468532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711688377) (lf 9150666016837537234984) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 7231916388498450808846) (lf 69825498701911) (lf 69825498701911)) (lf 141304358887647)) (node (node (lf 51131384569883) (lf 117658213859356) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325167) (lf 1117024657037197408) (lf 17114325167) (lf 17114325167)) (node (lf 893035) (lf 7231970438291049119770) (lf 893035) (lf 893035)) (lf 3227925)) (node (node (lf 1026919682362589316) (lf 139650460008506) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1486246157188972610) (lf 1112519959777230868) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7584194641) (lf 8191345275000580702288) (lf 7584194641) (lf 7584194641)) (lf 3277149))) (node (node (node (lf 110512261243017) (lf 900805692213452828) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482805) (lf 963856088607408156) (lf 1482805) (lf 1482805)) (node (lf 14295834777) (lf 1071941382837223450) (lf 14295834777) (lf 14295834777)) (lf 8389615675)) (node (node (lf 14429708439) (lf 1080969473014235200) (lf 14429708439) (lf 14429708439)) (node (lf 1126003273486450842) (lf 1144031964640034902) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690051153) (lf 9445615749340171108366) (lf 53332690051153) (lf 53332690051153)) (lf 70927023808625)) (node (node (lf 990895282651873428) (lf 139648580960286) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197728441) (lf 9372081032898448162936) (lf 141300197728441) (lf 141300197728441)) (node (lf 1639378441600868452) (lf 9445723842328297963546) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3195179)) (node (node (lf 3825606697) (lf 131955623329876) (lf 3825606697) (lf 3825606697)) (node (lf 5436465167) (lf 936847140595564592) (lf 5436465167) (lf 5436465167)) (lf 141303419347121) (lf 3260781))) (node (node (node (lf 1216014783430647814) (lf 94569275416616) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 516119) (lf 7822176178857304195102) (lf 516119) (lf 516119)) (node (lf 16846135515) (lf 1153024867827712060) (lf 16846135515) (lf 16846135515)) (lf 68726792364093)) (node (node (lf 10268876937) (lf 1135024763170685014) (lf 10268876937) (lf 10268876937)) (node (lf 106115557187741) (lf 8855274923874838855732) (lf 106115557187741) (lf 106115557187741)) (node (lf 15369789637) (lf 8117360107336654782484) (lf 15369789637) (lf 15369789637)) (lf 116061638510497148659695712)) (node (node (lf 10671595673) (lf 12081004596) (lf 10671595673) (lf 10671595673)) (node (lf 125908377247941) (lf 135804451094620) (lf 125908377247941) (lf 125908377247941)) (node (lf 9298240007368016167084) (lf 8191345257408394657840) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3522875)) (node (node (lf 129754989985965) (lf 131956831289446) (lf 129754989985965) (lf 129754989985965)) (node (lf 5839167571) (lf 1062957276212330564) (lf 5839167571) (lf 5839167571)) (lf 2007251) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 7449468943) (lf 138555109113976) (lf 7449468943) (lf 7449468943)) (node (lf 14698602707) (lf 1112511167710609488) (lf 14698602707) (lf 14698602707)) (lf 2056403)) (node (node (lf 95668115988618) (lf 92368305651752) (lf 95668115988618) (lf 95668115988618)) (node (lf 1515671) (lf 9150539910550412492830) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 1071964472581406788) (lf 14698569883) (lf 14698569883)) (lf 141304224768237)) (node (node (lf 1269787) (lf 131948912312387) (lf 1269787) (lf 1269787)) (node (lf 139101174472885) (lf 8486457139288823463994) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892455) (lf 8191201126827155750932) (lf 1892455) (lf 1892455)) (lf 141304358904001)) (node (node (lf 10604478616) (lf 14362706006) (lf 10604478616) (lf 10604478616)) (node (lf 1026937276964839556) (lf 129751499858028) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1957999) (lf 8781650074967428808752) (lf 1957999) (lf 1957999)) (lf 3440961))) (node (node (node (lf 1335435) (lf 12483387450) (lf 1335435) (lf 1335435)) (node (lf 62125695688745) (lf 8486258964412544385052) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832804037) (lf 693632417067646990) (lf 14832804037) (lf 14832804037)) (lf 7852433461)) (node (node (lf 83418980732527781374738436) (lf 900815592314437678) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639541) (lf 8412616109902717845544) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766813) (lf 1153052355618406510) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513900345131228)) (node (node (lf 6862900449933387776138) (lf 10201333784) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341807) (lf 1080973869248675912) (lf 4228341807) (lf 4228341807)) (node (lf 7584129097) (lf 9445723839029763080212) (lf 7584129097) (lf 7584129097)) (lf 3383707)) (node (node (lf 15369347241) (lf 12080382004) (lf 15369347241) (lf 15369347241)) (node (lf 14027399305) (lf 1153019920428040206) (lf 14027399305) (lf 14027399305)) (node (lf 1974385) (lf 8117504248913009967172) (lf 1974385) (lf 1974385)) (lf 3342667))) (node (node (node (lf 9597689991) (lf 1080947482781679640) (lf 9597689991) (lf 9597689991)) (node (lf 8855301943827497320616) (lf 9297969746852769595420) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967038103) (lf 999880490264281108) (lf 14967038103) (lf 14967038103)) (lf 2040055)) (node (node (lf 1237015) (lf 954865384912748602) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1135006073687605300) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 9445525677347623534606) (lf 69825364418591) (lf 69825364418591)) (lf 140203773386943)) (node (node (lf 10478164998020038606868) (lf 136349911810076) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 70922862567473) (lf 1144052852273938528) (lf 70922862567473) (lf 70922862567473)) (node (lf 16040960235) (lf 8117450182627737239578) (lf 16040960235) (lf 16040960235)) (lf 3490073)) (node (node (lf 11342766243) (lf 131954281152576) (lf 11342766243) (lf 11342766243)) (node (lf 1794187) (lf 1112492472388780058) (lf 1794187) (lf 1794187)) (node (lf 8657969233) (lf 9445732879214366670928) (lf 8657969233) (lf 8657969233)) (lf 3277151))) (node (node (node (lf 900812294652502150) (lf 1144000076588236828) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 103916265447573) (lf 1144000075715575836) (lf 103916265447573) (lf 103916265447573)) (node (lf 136353804877976) (lf 990888684172312624) (lf 136353804877976) (lf 136353804877976)) (lf 16980598971)) (node (node (lf 1261038683667218452) (lf 109960491696200) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723839311931) (lf 139649520484448) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585337444088922204) (lf 8707854072781503954958) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 70927023611969)) (node (node (lf 10671579279) (lf 105564391079976) (lf 10671579279) (lf 10671579279)) (node (lf 17248559289) (lf 98416626565146) (lf 17248559289) (lf 17248559289)) (node (lf 139104396091621) (lf 7674728336952530599984) (lf 139104396091621) (lf 139104396091621)) (lf 3309873)) (node (node (lf 12416524425) (lf 139652339056726) (lf 12416524425) (lf 12416524425)) (node (lf 12396716473473078771784) (lf 1153057306105086000) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 1085498367919390896) (lf 3260783)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 131404458762415) (lf 7379400274593406222360) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 1112518864292118608) (lf 1744981) (lf 1744981)) (lf 1728691)) (node (node (lf 10134659219) (lf 102266125246522) (lf 10134659219) (lf 10134659219)) (node (lf 1466519) (lf 1116987276863143976) (lf 1466519) (lf 1466519)) (node (lf 68725987057755) (lf 1062963870396416080) (lf 68725987057755) (lf 68725987057755)) (lf 139105067180221)) (node (node (lf 10404368998033204142098) (lf 139646433230915) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139100905971869) (lf 900825485033406528) (lf 139100905971869) (lf 139100905971869)) (node (lf 1108016365720846502) (lf 8117450179329202356244) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1157564759124410608)) (node (node (lf 12886179992) (lf 16644407416) (lf 12886179992) (lf 12886179992)) (node (lf 15503908999) (lf 140749501956224) (lf 15503908999) (lf 15503908999)) (node (lf 110621361578709332299202606) (lf 8191237177614407335996) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3178821))) (node (node (node (lf 172037) (lf 15301959780) (lf 172037) (lf 172037)) (node (lf 1369155862660497448) (lf 837764099160358940) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14295802005) (lf 936826796946096142) (lf 14295802005) (lf 14295802005)) (lf 16712114357)) (node (node (lf 117108525670547) (lf 837768496066019380) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639513) (lf 1134999473396383784) (lf 8120639513) (lf 8120639513)) (node (lf 995415378645057692) (lf 8191020979543525720078) (lf 995415378645057692) (lf 995415378645057692)) (lf 9335178535360133824700)) (node (node (lf 8043618172539877081226) (lf 92369446043676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575599) (lf 8855473093253559795784) (lf 12953575599) (lf 12953575599)) (node (lf 6778593321) (lf 9445804903823055896596) (lf 6778593321) (lf 6778593321)) (lf 3260685)) (node (node (lf 12148121733) (lf 105565599039546) (lf 12148121733) (lf 12148121733)) (node (lf 13490495625) (lf 882803943187972116) (lf 13490495625) (lf 13490495625)) (node (lf 62129856946225) (lf 9445669822222513602628) (lf 62129856946225) (lf 62129856946225)) (lf 3260753))) (node (node (node (lf 10134610055) (lf 756690508633669660) (lf 10134610055) (lf 10134610055)) (node (lf 1080969475564863656) (lf 8855301932278463594524) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430150857) (lf 792718205939744794) (lf 14430150857) (lf 14430150857)) (lf 2039929)) (node (node (lf 5838725143) (lf 1144016569262653498) (lf 5838725143) (lf 5838725143)) (node (lf 105016045559963) (lf 1080969475228827712) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612375) (lf 8707709957593427836942) (lf 140202699612375) (lf 140202699612375)) (lf 9445881518900173848766)) (node (node (lf 103914386186389) (lf 11544018974) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664571351088) (lf 9298276031209849946212) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16846282987) (lf 9445615755937240875034) (lf 16846282987) (lf 16846282987)) (lf 3277083)) (node (node (lf 11745419427) (lf 117661166649416) (lf 11745419427) (lf 11745419427)) (node (lf 14832771277) (lf 1112503467505221658) (lf 14832771277) (lf 14832771277)) (node (lf 141303419363565) (lf 8781650099156684619868) (lf 141303419363565) (lf 141303419363565)) (lf 3408225))) (node (node (node (lf 17985404932) (lf 900806796221415454) (lf 17985404932) (lf 17985404932)) (node (lf 16443220149) (lf 9150620974244193681436) (lf 16443220149) (lf 16443220149)) (node (lf 1794139) (lf 1153018270757945392) (lf 1794139) (lf 1794139)) (lf 16846250171)) (node (node (lf 84122774184073) (lf 116557561462868) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738221977629) (lf 1144040760733057126) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772459235) (lf 6936669407425293664276) (lf 15772459235) (lf 15772459235)) (lf 70926889525345)) (node (node (lf 14966579351) (lf 125355600674856) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 103366106611772) (lf 1613893) (lf 1613893)) (node (lf 139104396091565) (lf 8781532981377116962864) (lf 139104396091565) (lf 139104396091565)) (lf 3506485)) (node (node (lf 163834346455074) (lf 16643981408) (lf 163834346455074) (lf 163834346455074)) (node (lf 1513271053890756680) (lf 1153024867290284083) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1007733) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 10470121500) (lf 1106053) (lf 1106053)) (node (lf 855780697969049742) (lf 7379508360984463310872) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12544200348022960848916) (lf 1062970470351863900) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 8121131109)) (node (node (lf 14161207443) (lf 126455381057638) (lf 14161207443) (lf 14161207443)) (node (lf 1368215) (lf 7379481348182792060968) (lf 1368215) (lf 1368215)) (node (lf 53332555767837) (lf 1062970467466182748) (lf 53332555767837) (lf 53332555767837)) (lf 141304224719037)) (node (node (lf 102815008792731) (lf 1117024657037197379) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298023808194401697948) (lf 1135012667535917120) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6913040425) (lf 9445615752638705991700) (lf 6913040425) (lf 6913040425)) (lf 1157564758855909568)) (node (node (lf 11611218083) (lf 105564793733166) (lf 11611218083) (lf 11611218083)) (node (lf 15436791942) (lf 806241099852414990) (lf 15436791942) (lf 15436791942)) (node (lf 140203907735727) (lf 8191345264005464424508) (lf 140203907735727) (lf 140203907735727)) (lf 3293509))) (node (node (node (lf 1122437) (lf 17046790270) (lf 1122437) (lf 1122437)) (node (lf 106114751783081) (lf 1080958479038808092) (lf 106114751783081) (lf 106114751783081)) (node (lf 134704470204565) (lf 1071934785767456782) (lf 134704470204565) (lf 134704470204565)) (lf 16443547861)) (node (node (lf 117110136316053) (lf 98965375418420) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622837) (lf 9150611973642008690728) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616360984732) (lf 6936669404126758780942) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 115457138711704186634616894)) (node (node (lf 51129237069845) (lf 105563585773596) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325087) (lf 1080981565830070358) (lf 12819325087) (lf 12819325087)) (node (lf 8120770601) (lf 8117360110635189665818) (lf 8120770601) (lf 8120770601)) (lf 3211535)) (node (node (lf 810742502202294404) (lf 131953878499386) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 745539) (lf 1062947928283119636) (lf 745539) (lf 745539)) (node (lf 70926084202577) (lf 8707863109667572662340) (lf 70926084202577) (lf 70926084202577)) (lf 3359063))) (node (node (node (lf 1368199) (lf 864776899690758172) (lf 1368199) (lf 1368199)) (node (lf 1532083) (lf 8855337961075482624028) (lf 1532083) (lf 1532083)) (node (lf 14430052505) (lf 990876589544407066) (lf 14430052505) (lf 14430052505)) (lf 1153058410315284664)) (node (node (lf 10671546515) (lf 105562445185088) (lf 10671546515) (lf 10671546515)) (node (lf 855787295844221082) (lf 1026930677746794568) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610177982622) (lf 8191237152325639897102) (lf 122610177982622) (lf 122610177982622)) (lf 70927023841393)) (node (node (lf 14832345237) (lf 10603986974) (lf 14832345237) (lf 14832345237)) (node (lf 17248559295) (lf 9298276037806919712880) (lf 17248559295) (lf 17248559295)) (node (lf 1639371844329750628) (lf 9445669799132769419290) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3408159)) (node (node (lf 15503515783) (lf 138551887888456) (lf 15503515783) (lf 15503515783)) (node (lf 15906611405) (lf 1062947928685772826) (lf 15906611405) (lf 15906611405)) (node (lf 141303419363505) (lf 9445804943405474496604) (lf 141303419363505) (lf 141303419363505)) (lf 3178861))) (node (node (node (lf 1171471) (lf 1116979578335592478) (lf 1171471) (lf 1171471)) (node (lf 516153) (lf 9298275991627431346204) (lf 516153) (lf 516153)) (node (lf 6376087579) (lf 999902480496836668) (lf 6376087579) (lf 6376087579)) (lf 70926889492573)) (node (node (lf 12416393365) (lf 117657073090646) (lf 12416393365) (lf 12416393365)) (node (lf 11658900736126696767516) (lf 1144050656337707128) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1876069) (lf 9445426601454356086804) (lf 1876069) (lf 1876069)) (lf 70926621089857)) (node (node (lf 87421577519247) (lf 138549740404776) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953940565910645915652) (lf 114361222889552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307497500845) (lf 8707800048277673082928) (lf 130307497500845) (lf 130307497500845)) (lf 3359035)) (node (node (lf 15906250925) (lf 131956697071716) (lf 15906250925) (lf 15906250925)) (node (lf 131955422757064) (lf 990899682174271556) (lf 131955422757064) (lf 131955422757064)) (lf 2023669) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 1409091) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715618958) (lf 9371657643955939688476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916693) (lf 1153057309192093790) (lf 14295916693) (lf 14295916693)) (lf 8389566549)) (node (node (lf 29139004497941) (lf 138550008963196) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 9150368779262130241576) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 1071978766232567902) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139104664527069)) (node (node (lf 120409073885339) (lf 1144050654123114616) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 9372026958916594040896) (lf 1564735) (lf 1564735)) (node (lf 8121016393) (lf 8781587009179482718228) (lf 8121016393) (lf 8121016393)) (lf 3416479)) (node (node (lf 15369347235) (lf 139649654702126) (lf 15369347235) (lf 15369347235)) (node (lf 14027399365) (lf 990890333842407438) (lf 14027399365) (lf 14027399365)) (node (lf 1080995317913796782) (lf 8781650081564498575420) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3162443))) (node (node (node (lf 1613957) (lf 954846693215076376) (lf 1613957) (lf 1613957)) (node (lf 132503030833321) (lf 7084360458003596869660) (lf 132503030833321) (lf 132503030833321)) (node (lf 1540295950055694358) (lf 846758102933405716) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 991351)) (node (node (lf 7822230220957885309074) (lf 1116991672963498036) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416524441) (lf 9298275998224501112872) (lf 12416524441) (lf 12416524441)) (node (lf 53332690001951) (lf 7674638246268285353998) (lf 53332690001951) (lf 53332690001951)) (lf 141304358887615)) (node (node (lf 4093878293) (lf 10469769244) (lf 4093878293) (lf 4093878293)) (node (lf 17114325151) (lf 1135039055815114848) (lf 17114325151) (lf 17114325151)) (node (lf 7449960547) (lf 8117414153830718210074) (lf 7449960547) (lf 7449960547)) (lf 3277077)) (node (node (lf 1026919682631024772) (lf 109964048269376) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1794253) (lf 1153019920830693396) (lf 1794253) (lf 1794253)) (node (lf 7584194609) (lf 8707854109065387671632) (lf 7584194609) (lf 7584194609)) (lf 3293533))) (node (node (node (lf 756688309476966532) (lf 85771235885084) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11363716799950966136882) (lf 9371909845535072895004) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711852185) (lf 1153006176130039834) (lf 16711852185) (lf 16711852185)) (lf 8523833435)) (node (node (lf 14429642887) (lf 1116998270033264704) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 125355869110368) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329693) (lf 8191291195521168441358) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808609)) (node (node (lf 1302559) (lf 11544100904) (lf 1302559) (lf 1302559)) (node (lf 12953559217) (lf 98415821258766) (lf 12953559217) (lf 12953559217)) (node (lf 132507057873125) (lf 8117414165925346115632) (lf 132507057873125) (lf 132507057873125)) (lf 3309867)) (node (node (lf 11879653543) (lf 138552693194836) (lf 11879653543) (lf 11879653543)) (node (lf 7449862223) (lf 1112503468981616688) (lf 7449862223) (lf 7449862223)) (lf 132507057660081) (lf 3309933))) (node (node (node (lf 1216014783430770703) (lf 810740301231980584) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 93696104730989123072213014) (lf 963864888861179934) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 936856483760046148) (lf 14832853147) (lf 14832853147)) (lf 114852675792889672658419772)) (node (node (lf 12416393365) (lf 1144031962425442390) (lf 12416393365) (lf 12416393365)) (node (lf 139101174472891) (lf 8855301945472603127860) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443613413) (lf 8707655917696434176020) (lf 16443613413) (lf 16443613413)) (lf 141304359002361)) (node (node (lf 12953313437) (lf 12483657786) (lf 12953313437) (lf 12953313437)) (node (lf 1026937276964864197) (lf 122057804283998) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8855504637150434525356) (lf 8707854091473201627184) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3277117)) (node (node (lf 1433647) (lf 136354877866086) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1112518863486812228) (lf 6107603027) (lf 6107603027)) (lf 2007219) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 548869) (lf 548869)) (node (lf 97318524477583) (lf 139654620758136) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 1062963868517138483) (lf 14430134419) (lf 14430134419)) (lf 2056371)) (node (node (lf 783713206178758790) (lf 1134999474403246120) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2023609) (lf 1080950779504492574) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 1153029265874223172) (lf 16846119067) (lf 16846119067)) (lf 141304224768221)) (node (node (lf 32437673631771) (lf 136348770959456) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557073053) (lf 9150539925943575281722) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040911075) (lf 8707709960891962720276) (lf 16040911075) (lf 16040911075)) (lf 141304224751857)) (node (node (lf 105563720745112) (lf 1409120) (lf 105563720745112) (lf 105563720745112)) (node (lf 15503909065) (lf 135805524836460) (lf 15503909065) (lf 15503909065)) (node (lf 110621361578709332567834702) (lf 9445732861622180626480) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3506497))) (node (node (node (lf 1335443) (lf 12886040640) (lf 1335443) (lf 1335443)) (node (lf 62126769446959) (lf 8855193845887406506012) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443482325) (lf 792711608869978126) (lf 16443482325) (lf 16443482325)) (lf 16980582645)) (node (node (lf 83418980840616371454885892) (lf 954858787842981934) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543129) (lf 8486403086197690269736) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717709) (lf 6936642382528994508814) (lf 139103053717709) (lf 139103053717709)) (lf 9445872513900345131196)) (node (node (lf 8043492070650799079562) (lf 131951596797976) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341791) (lf 1135017065582428232) (lf 4228341791) (lf 4228341791)) (node (lf 7584129065) (lf 8781650059574266019860) (lf 7584129065) (lf 7584129065)) (lf 3178765)) (node (node (lf 12148088965) (lf 131953475846196) (lf 12148088965) (lf 12148088965)) (node (lf 1646729) (lf 1153057303823384590) (lf 1646729) (lf 1646729)) (node (lf 7584211053) (lf 8191291225207982391364) (lf 7584211053) (lf 7584211053)) (lf 3178833))) (node (node (node (lf 10134560903) (lf 1134990678310223896) (lf 10134560903) (lf 10134560903)) (node (lf 1080961229026328744) (lf 7084387479601361141788) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761431) (lf 1062930885047582740) (lf 1761431) (lf 1761431)) (lf 2089207)) (node (node (lf 2080579607) (lf 963872584167505978) (lf 2080579607) (lf 2080579607)) (node (lf 4094124059) (lf 864793394579767354) (lf 4094124059) (lf 4094124059)) (node (lf 105785658228184424664186958) (lf 7231970431693979353102) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445881521099734106334)) (node (node (lf 10537361557) (lf 138548935098396) (lf 10537361557) (lf 10537361557)) (node (lf 11806208975238779568176) (lf 8855473108646722584676) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906726115) (lf 8191237158922709663770) (lf 15906726115) (lf 15906726115)) (lf 3522841)) (node (node (lf 11745435815) (lf 136352327729216) (lf 11745435815) (lf 11745435815)) (node (lf 1925259) (lf 882803943590625306) (lf 1925259) (lf 1925259)) (node (lf 8657969201) (lf 8781713142954398154832) (lf 8657969201) (lf 8657969201)) (lf 3318163))) (node (node (node (lf 900812294652502148) (lf 756691608145297438) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416622741) (lf 8855464061865049227292) (lf 12416622741) (lf 12416622741)) (node (lf 1117010369560772760) (lf 999895883427070000) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 17114816747)) (node (node (lf 153935386189846) (lf 1080973871060746312) (lf 153935386189846) (lf 153935386189846)) (node (lf 33539064504349) (lf 1035953270164340836) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585337444088922192) (lf 8707863079980758712334) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 70926889590897)) (node (node (lf 12819095707) (lf 109962437656616) (lf 12819095707) (lf 12819095707)) (node (lf 17248559281) (lf 135800021909530) (lf 17248559281) (lf 17248559281)) (node (lf 132507057823949) (lf 8117450194722365145136) (lf 132507057823949) (lf 132507057823949)) (lf 3375413)) (node (node (lf 828759099802173576) (lf 15301640288) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1513262256791076936) (lf 882808893070671932) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 9445818464107209818288) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 131403519221903) (lf 8855139800492854706200) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132995624981) (lf 1071971072536854608) (lf 51132995624981) (lf 51132995624981)) (lf 9224480056518695862450)) (node (node (lf 10403094675) (lf 105564660129856) (lf 10403094675) (lf 10403094675)) (node (lf 1564839) (lf 6641611585233067819048) (lf 1564839) (lf 1564839)) (node (lf 51133398294557) (lf 1071971069651173456) (lf 51133398294557) (lf 51133398294557)) (lf 139105067049149)) (node (node (lf 10404369013426501156891) (lf 1135032459752079460) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100905906333) (lf 1026926274868412480) (lf 139100905906333) (lf 139100905906333)) (node (lf 7584145509) (lf 8191237155624174780436) (lf 7584145509) (lf 7584145509)) (lf 9482770506747171700928)) (node (node (lf 1335331) (lf 16912842876) (lf 1335331) (lf 1335331)) (node (lf 15436792008) (lf 140754065358976) (lf 15436792008) (lf 15436792008)) (node (lf 140203907735787) (lf 8707746011679214305340) (lf 140203907735787) (lf 140203907735787)) (lf 3195205))) (node (node (node (lf 565253) (lf 16107266160) (lf 565253) (lf 565253)) (node (lf 1369155863667154990) (lf 864785696924631068) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16443416725) (lf 990869992474640398) (lf 16443416725) (lf 16443416725)) (lf 16980549861)) (node (node (lf 99516339658901) (lf 864790093830291508) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526453) (lf 1144006672785342504) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763703452) (lf 8707529813608332689422) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445872510601273245884)) (node (node (lf 1286173) (lf 11544002588) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 9150620998433449492552) (lf 12953575583) (lf 12953575583)) (node (lf 8121098313) (lf 6936768489915630878746) (lf 8121098313) (lf 8121098313)) (lf 3293453)) (node (node (lf 15369412781) (lf 109963645616186) (lf 15369412781) (lf 15369412781)) (node (lf 14027399305) (lf 1112496870032703508) (lf 14027399305) (lf 14027399305)) (node (lf 8657969263) (lf 8191345268403510935620) (lf 8657969263) (lf 8657969263)) (lf 3293521))) (node (node (node (lf 11208351879) (lf 94568470110236) (lf 11208351879) (lf 11208351879)) (node (lf 434227) (lf 9150449837458353291292) (lf 434227) (lf 434227)) (node (lf 16711868629) (lf 846761401468289050) (lf 16711868629) (lf 16711868629)) (lf 13872528070710259515448)) (node (node (lf 10268893331) (lf 900825487919087680) (lf 10268893331) (lf 10268893331)) (node (lf 138001528627387) (lf 1116998272247857216) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699612319) (lf 9445579720543152078862) (lf 140202699612319) (lf 140202699612319)) (lf 9408965512754617893054)) (node (node (lf 121506572230805) (lf 102265185058846) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691421873) (lf 9372063007504822370404) (lf 106115691421873) (lf 106115691421873)) (node (lf 1941613) (lf 8117504225823265783834) (lf 1941613) (lf 1941613)) (lf 3293467)) (node (node (lf 15503515811) (lf 13422559304) (lf 15503515811) (lf 15503515811)) (node (lf 15906513101) (lf 990890334647713818) (lf 15906513101) (lf 15906513101)) (node (lf 132507192107217) (lf 9445732885811436437596) (lf 132507192107217) (lf 132507192107217)) (lf 3490145))) (node (node (node (lf 2195460) (lf 86870747512862) (lf 2195460) (lf 2195460)) (node (lf 134702859460757) (lf 9150666010240467468316) (lf 134702859460757) (lf 134702859460757)) (node (lf 6376104027) (lf 882808890184990780) (lf 6376104027) (lf 6376104027)) (lf 16846119099)) (node (node (lf 10268893321) (lf 1080980468130512980) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311925) (lf 1135039059036438640) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772475619) (lf 7231817312605183361044) (lf 15772475619) (lf 15772475619)) (lf 70926889525313)) (node (node (lf 12819095695) (lf 126455112319016) (lf 12819095695) (lf 12819095695)) (node (lf 55531042054213) (lf 135802303610940) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507057627309) (lf 9445615768031868780592) (lf 132507057627309) (lf 132507057627309)) (lf 3522869)) (node (node (lf 163834346553390) (lf 16912449632) (lf 163834346553390) (lf 163834346553390)) (node (lf 132505178579145) (lf 1153024867290767420) (lf 132505178579145) (lf 132505178579145)) (lf 958547) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 10604339230) (lf 1138821) (lf 1138821)) (node (lf 1071961176731410598) (lf 1080947480969609240) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544308438262509764628) (lf 1153042462899437660) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8121131093)) (node (node (lf 14161240211) (lf 131952939196528) (lf 14161240211) (lf 14161240211)) (node (lf 2023591) (lf 7822203205952626606120) (lf 2023591) (lf 2023591)) (node (lf 68725987057693) (lf 1071977666720940124) (lf 68725987057693) (lf 68725987057693)) (lf 141304224653533)) (node (node (lf 120407194837147) (lf 1135039056821846128) (lf 120407194837147) (lf 120407194837147)) (node (lf 9298023808194401632412) (lf 1144019866924875840) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8121098343) (lf 8117504222524730900500) (lf 8121098343) (lf 8121098343)) (lf 1157563659344281792)) (node (node (lf 12148088995) (lf 11677728814) (lf 12148088995) (lf 12148088995)) (node (lf 1646665) (lf 846775145766289422) (lf 1646665) (lf 1646665)) (node (lf 131407411994799) (lf 8707854098070271393852) (lf 131407411994799) (lf 131407411994799)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 810731505138958360) (lf 13221568645) (lf 13221568645)) (node (lf 132503030849705) (lf 1116987276057837596) (lf 132503030849705) (lf 132503030849705)) (node (lf 9003002017000365523092) (lf 1152999579060273166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443547829)) (node (node (lf 117110136348821) (lf 1026919680415924276) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526441) (lf 8855473075661373751336) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 8707556835206096961550) (lf 1826911) (lf 1826911)) (lf 141304358985967)) (node (node (lf 4093878299) (lf 109961632350236) (lf 4093878299) (lf 4093878299)) (node (lf 17114325179) (lf 1117018059967332448) (lf 17114325179) (lf 17114325179)) (node (lf 1925227) (lf 8707655920994969059354) (lf 1925227) (lf 1925227)) (lf 3293455)) (node (node (lf 1026919682631073954) (lf 136351925076026) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 876611) (lf 1112518860265586708) (lf 876611) (lf 876611)) (node (lf 62129856716849) (lf 9445732872617296904260) (lf 62129856716849) (lf 62129856716849)) (lf 3424599))) (node (node (node (lf 92919001325703) (lf 864776894858919964) (lf 92919001325703) (lf 92919001325703)) (node (lf 1466531) (lf 9150485866255372320796) (lf 1466531) (lf 1466531)) (node (lf 16711868569) (lf 999883788799164442) (lf 16711868569) (lf 16711868569)) (lf 2056315)) (node (node (lf 14429642899) (lf 1026926277485690944) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065261234) (lf 1080973873275338824) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139652943790238) (lf 8707745986390446866446) (lf 139652943790238) (lf 139652943790238)) (lf 70927023841377)) (node (node (lf 14832607389) (lf 136350046027806) (lf 14832607389) (lf 14832607389)) (node (lf 106115557171377) (lf 9372063014101892137072) (lf 106115557171377) (lf 106115557171377)) (node (lf 1639378441600868458) (lf 8191345245313766752282) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3440927)) (node (node (lf 8486285992611741450374) (lf 139651399532616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6376005711) (lf 1071955127940530202) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 9445795937305731367006) (lf 132507191877809) (lf 132507191877809)) (lf 3195245))) (node (node (node (lf 1215997190170861574) (lf 1134993976845107230) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 466967) (lf 9372062967922403770396) (lf 466967) (lf 466967)) (node (lf 14967087323) (lf 1062952875280138300) (lf 14967087323) (lf 14967087323)) (lf 70926889492541)) (node (node (lf 1253525) (lf 1035945571368353878) (lf 1253525) (lf 1253525)) (node (lf 11658900734477227950108) (lf 1144052855360962684) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7315693637) (lf 7231916391796985692180) (lf 7315693637) (lf 7315693637)) (lf 70926620958785)) (node (node (lf 105014032031887) (lf 139649252048936) (lf 105014032031887) (lf 105014032031887)) (node (lf 112713432342661) (lf 135803645788240) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104127393965) (lf 8781587024572645507120) (lf 139104127393965) (lf 139104127393965)) (lf 3391803)) (node (node (lf 130304812916909) (lf 136354743648356) (lf 130304812916909) (lf 130304812916909)) (node (lf 16107839692) (lf 1112510067393658948) (lf 16107839692) (lf 16107839692)) (lf 2056437) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 11678081070) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 774711505353768988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785989) (lf 1153051258992459884) (lf 121510330785989) (lf 121510330785989)) (lf 8389566517)) (node (node (lf 46731190542357) (lf 139649520590974) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543157) (lf 9297942731852075089960) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 1153043559525384286) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139104664527037)) (node (node (lf 102815008776339) (lf 1144052853146370172) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362592315) (lf 9298276011418640646208) (lf 4362592315) (lf 4362592315)) (node (lf 8121016361) (lf 9445669795834234535956) (lf 8121016361) (lf 8121016361)) (lf 3449251)) (node (node (lf 15369412771) (lf 102266661453876) (lf 15369412771) (lf 15369412771)) (node (lf 1646789) (lf 999897533097164814) (lf 1646789) (lf 1646789)) (node (lf 1144046262788374702) (lf 9445732868219250393148) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3195211))) (node (node (node (lf 1105927) (lf 963853892469833752) (lf 1105927) (lf 1105927)) (node (lf 132504104607917) (lf 7379508363183486566428) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038163) (lf 882786899952435220) (lf 14967038163) (lf 14967038163)) (lf 1040503)) (node (node (lf 7822230218758660702340) (lf 1135006071473012788) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622825) (lf 9372080988917983051816) (lf 16711622825) (lf 16711622825)) (node (lf 53332689936415) (lf 8117360104038119899150) (lf 53332689936415) (lf 53332689936415)) (lf 141304358756543)) (node (node (lf 6241361941) (lf 125354795368476) (lf 6241361941) (lf 6241361941)) (node (lf 9371810785588751483038) (lf 1144046255204073568) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8255299691) (lf 8191201130125690634266) (lf 8255299691) (lf 8255299691)) (lf 3375385)) (node (node (lf 1026919682631073924) (lf 12885688384) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1925325) (lf 1153057304226037780) (lf 1925325) (lf 1925325)) (node (lf 70926084186193) (lf 9445723872015111913552) (lf 70926084186193) (lf 70926084186193)) (lf 3342685))) (node (node (node (lf 900803497552822404) (lf 1080949681804935196) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93091568025198314593337364) (lf 1080949679992864796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711753881) (lf 846773496096194608) (lf 16711753881) (lf 16711753881)) (lf 17114833147)) (node (node (lf 7895918115861830975622) (lf 1135012668542779456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 126455380754528) (lf 1548349) (lf 1548349)) (node (lf 70925010329681) (lf 8707800029585975410702) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808577)) (node (node (lf 52228882915343) (lf 95668786282536) (lf 52228882915343) (lf 52228882915343)) (node (lf 141300197728433) (lf 135799216603150) (lf 141300197728433) (lf 141300197728433)) (node (lf 139104396091627) (lf 8191201142220318539824) (lf 139104396091627) (lf 139104396091627)) (lf 3326251)) (node (node (lf 11342766217) (lf 14362083414) (lf 11342766217) (lf 11342766217)) (node (lf 6375989263) (lf 1112511165563125808) (lf 6375989263) (lf 6375989263)) (lf 141303419117745) (lf 3342701))) (node (node (node (lf 9961593105864873598982) (lf 837761898996252712) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1515699) (lf 94568603975710) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 990899679288590404) (lf 14967070931) (lf 14967070931)) (lf 114852675792889672658288700)) (node (node (lf 12416393353) (lf 125353654517856) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021045) (lf 1080962874132398132) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906676933) (lf 9445525680646158417940) (lf 15906676933) (lf 15906676933)) (lf 141304359002305)) (node (node (lf 12953313433) (lf 12886310976) (lf 12953313433) (lf 12953313433)) (node (lf 954875284611965060) (lf 135804585312350) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9298240007368015970476) (lf 8781641067768174051376) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3326269)) (node (node (lf 3288719375) (lf 136355548954736) (lf 3288719375) (lf 3288719375)) (node (lf 14430150867) (lf 1153057307447263300) (lf 14430150867) (lf 14430150867)) (lf 2056439) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p29750 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa740e08645103222d43a186290caa0aec457871f0df21b9445d88c10aca197c35286410d4d1d0e22288b50872008c1e2840b0c8a0f1c01288b70e86195413f8281057622bc38f86f90dca22ec460865f0c1e1b242c884f28e8719142fb86270e3e22fc37686d71176230419886c90b22145445c44458c8a18b415a8654853b1914012801704b60a7422286548e7f028407247258e4a1fac2f94641878a0f04320429d838210e400e829d072919060ab84ac853b0a7432882bb04b6009400b864103751c8613d87408c83009400b84eb073e140c0da85730ad2392c48b8e4511b50d1e14182810d92180c286429d838210e400e839084f720143b442798cd61b2a0e0c6450c8219540e0827b04f20ad416082bb053a0a0440c872108b2114c47588b311a620fc47a86250142231c37886f90dca0b8447d88f911fa097c32f87690d921c742ca8783068d1c8632286410caa070416082bb0502206400e801700c61c8422788d311ea238c37886f90dca23ec47c88fd0cbe1b242c8852111ed1c86322865505820a14140806b00d2118c3908841018e1d0c43747218c8a19541608463056a0aec14282810e42191432a82c105760a14140806b00d21cfc41c80c70e8621aa39fc6450caa0a1414086f90dca1cfc16088430a4220ea39fc06b00d2031c39f88790e87110c0bc473f8cbe1b2436584d110da21cc290859110e11c860118017017e0f141e0806b00d2211c25580c70e3e1c84050873f11be21dc372817909a2247a39fc49318851c8647886f111a11c7e45f86f1115d1906012862d002e111631481ba8387009400e86c90d9616542c884451c8d0706322881905020a7415d82c10382070c22788d3107e231c47a831f05c21be437886e511f223ec47e80e70cbe1d0c364871f0b2a1e141a3c3471151070e40c81c105820aec14e828104fe191403581c3107a234447686f90de21b9447788f111e6039c32f874305ba1b2438f88c50b2a1e1418f82e1114e0d1e111834683830ad416082bb053a0a0413f864500d620dc45788b50df21bc437288bb117e2304073865f0e7e0b743648725115a16542c8877104a20c7c45088b90382190413e41c38046005c15a82c1017e0aec00e86250386190442180a10e42114c0318b628e43093c14e88d30e42231a0e1c2bb05060a0440c80691156070c46988c70ece0704454821f0b26166447c86e311f9070e40c88ab002e0ad432882bb07820094229837f0386233c299852d11b6235c27588458a0615a40da41c3802e0074160845300c6206445581c3108602843128023056a02fc14e828505060a04322806b00d22114301850d1c4a05e446186f90de2212432f8591122d230e727886e90931bc437288490cca247a455c1c30046005c15a82c1017e0a14140806b00d223940bc88e8908b0a0413f806b05ba20640e188430142189414e828300d22114424890b11921b8c3b38903038222ac2c9821e9093093c37288cd0e430394170874504be1c843b64845850209fc00b82b50ca2191401286cb087e183c27581ba90870b0415d82810c8a20e44218841108e1be437288451092197c2c886c88387070c72e87671186231e140827f00d6231c16e866b0cca23f436c88fa91d3007400b884311ee21c4050845300c6393a472c8e5088623da472c1c31cba1d9c461828104fe0f1403588c705ba19ac26948c3850209fc03584530a42239446186e505ba19ac4744e5d8576234c2298521119d1d9e312824f053a0c7c170827d0ee21c943b3825c9cb71d0c3fc87849cb3189c32a4e578662197c72886ca9cab181c14d4e538cbe183a728c3c502fe1352727c06b00d2308c622815f18713936323833b0d961b3430382090535392e72586f90dda237a725c8d50dde242246ec8dd0df2241a724c0df0535391e0eb829a9c8b1bc44814e438e421d12720c4d102f1378612a8de09c7f0954323866b0c1d211e42088470de220e271ec0fb00c537863358de09c7714ec2ab4e39901a1ed210dc65f0d91086610c828f043538de07b8155031938d60c881d68e7b1f9c39e4e3388fa049a718c16702c604ac12a82d70bfe0a6a357c6af0bee1aaa717c2550cca0b6a716c25505a92d5e31886ac89e319240e784f10a192d5658b8b3f0dea2d0a58ccb1916aa1b645ab4e2b82aa10cc2564e298c6a140a713c2bd03cd389622183909c471f643c8c7f10f21388615b81e71c3f0a3c1b4443d8c8610f270ec91d120e1b9446e4e1b856e0af40c54e1984b203546f14e17857a09640678de29c2b01a4041489583a613ac286487b912a147c43d4e13845a384639487ff0ec5018603480810106018402f80db06720af46f14e0f8b7a38323acc7fd0eb11c66037872b0e321e441b94e0d89ee1552705c49f1c131cb43aec7e70f751c6e38d875c9c0f15141e44e0581e602e2701c5dd07ed380623f860e8eb71ffc3ad4dff840601ea6f3cde70eb537f624183c89bf7150410081ec9bf316b42aa4df78a7615526fac1e300c137ce3ac87fd0e4d37c61e785cf07e937be1d981ec9bdb1c9c399c7fd0e6537ae077829a8e931ff43a44de98e96379e3ff87349bcb1f743e3872e8f9f1f443e743fb87f610ea6f1c64903960a6a6f0c33705b9377e0cc81ab005137766ee8b530a4e2ae26eec50f0a2a2aea6edc1cb0a1937660ca81a30051) (q (ReplayFast.packedGroup 6 0x97413d87cc911b0f041f9488b878222161d783f2910704040c347b58f6a21fa440c4190c1d21fe0e08849106121f60118017107d195632a84450382195412982b10c6609cc1e283c110fe197c43e86a890ff19540e081a1113e226c36e889290fb10a4435c155095919560e086551093191415f8e588d5f0cec2ce4655906221ac0e086af0fe60adc32a8025002e21e4424833106d208ec0de486b83821abc3f982b70caa244c43c833106d208ec43547f38fe6240c48986f711b51fce46e87f30de62352424c62f03820f1c1e283c110f21fcc37986470cbe235442486a890d719cc0e083c7078a0f0448189130dba1bdc43c88a911b6191c32f8849895a0adc19886c906d208d40c0859d108711ac1c384648fe71bd437b89028edf0a3c14081e68d5f1abc0e0876f10621ed641586f7104d1dbe15b833104820da2357c6550382009400b86ab04821abc0c0846b1c420ebc3b785ea8d5f1aac0358e2f078a0f04256884910861aba355c6ab1c39195601280170c621fcc25486a90d5e17fc32f86550f6a21aa43cc8790de61b7448c46558caa0702435c025002e241c48e86e10ede244a3f9c63100d638bc0e087f310d620c4323865490d707044358e1d10eb191432ac2bf0ca921ae0e082b71092219e322865490930adc1e2806b120e232c45e8863123a0b9c370891304820da4197887509ae13040838d3e907f03dc05c47f38c621fcc35486af0cbe210a3f9c1c10c621fcc41f865f0d16212448586db120609040fd889290931bcc36e8919048207ec44f483f8c621fcc353883f1087009400b87b58f6a1bcc36e876f12311ed6012801712161b6c3da483f83820adc32383310d920da42e8823b112e20f6379882a8fe71aac32f86a7004a005c42188d50dea1ed6481876f8aca15b40de429d8aca06f20e1c7f30f6907060e181c1053a1aac32f876f110a235437a89030c8e147c2958901117223fa3b7c1c10dee0a740e186ab0de6236c32f88808d5722ac45d429d853a03dc0e181c110d206040bf876f05fa205441e80f7078a0f042288455095a21ac355476f853a070c0e0876f107b20fc41586dd10691dbe14e8181038603dc43481c1078a0f0422884ad0d5e1dbc41586f3105d1aae0358885110621f443386ab10fd1dbe01280170aca06ea0e1c29d0382211442488af116e0ae432383310ede03c40bf81c311160a6c129883c9117070445788b7053a2114198817f0c8e0f1445986cd10f7110c26a476f8662191c15c80f10ede394436586cd0c0e22cc14d476f8782005c228845506fd070e32383c50bee17f436581c309a9193619b864c8e471c8c3b7425f849e097a439c6470cbe1b1a435c5351051215642a86f510bd21a61298305055e18cc139484f8a62213a3f9c80d0fe5213e29a88e68c9b01ac12a866b05b90c3e11f81fb004a005c443429d9056070437986dd061e0a7445088b5113e0c2444e429d83821ba4419830f03821bcc4358025002e197c14e889706121abc35485730c6606ea14ec30f0662191c32f86c910d607043268591053a119431886a9061221ea14ec30f0662191c32f86c90b2221ac0e0829d10d2213c31886a90612206a434c3310c8e094c15781c2909f008c00b80bf109e1abc2b6887a909f01ac43982fd06122244427888d10d2222c355c0a3092a041c679430f83821bdc36e86f310d61934422888f11b623842b6865f0d561a94187863108ca0a740c348bb91c21bdc48547f78ff21fda440c8810c8e147c29588d911ae22e62c884eb0a1a0a3c364486f8192031c47a829d10dd22de45a890b0da6242245ac6e90dba247a459c025003a16442ca81d6915f22bc48186e9122d22be37386f3121122a61e383c11232245c357865f0afa229e31786a890f3240c36d890a90d70f141e0886b095a055443c48a18de61b7448c823f113d21e60e0864d10d611941e083c5095612b4439887910561bcc40d88a903f61a7443b88a090f322ac43c890b053a062a43cc025002e210c319862f037521ce185830f10e521c60128017036921b6295882c90d707042148425084e21e40ab886b0d1e229c0c388ab10e21bcc37b888111b62384323833d0d9216444364871838222ac44288d512161bd4323833d12061b242c8887091571b7436f88d4914f009400b8305061206d2320c06b04aa190243cc82b078a0f0437986e90dba210c43b8879025e12c4453881b115308fc41748a7804a005c44e865f0d4e06d4450c025002e15cc0dd489d9232228444f487990f2227243bc253055e09ca421c8771085227644e84a910be213c450c56d03f522760128017113a245c0fd88878ad206ea43cc8790952227411f891690f3217c11f884e90ef1bcc36e86f711c2223c46d865f0ada1a9a439c88f0dee224a438c51f120121b628f88d890d70f141e084b1108a2124181883c909322143748886908f09ec3fa48459086242437588d490871ba437b88de907b14c428f852b10861ba447f8903107a2402421c917121e244441ec4eb107920fe3238e56907b009400b8844907318bc2b285030c061a9214ec33d053920de67681391a051fae31986a88f0b18cc32f86a88f071c8c3c4477181ee02ea3b3c10100b91d0e27585028e3f396c073464186560b5214ec06b00d2036c72041c1906200740e08439053a11641c8429d888a) (ReplayFast.packedGroup 6 0x20143f647c1900a200a3bbc8050eed1dce3fe87728f471ff43f047a18ffa1f022f9c7ef0be50eee3d083ba8f3f1e7c1dd479d8f460eea3b9c79d077509f63b9827c9c6700dc1c0421b8c8e086a6edc06b1c6522563248894825301ac094412580d60492095c06b025504b6035812c810f01a404346c78c8e1b1a16ec25505b90b6e12a82da8d9f191c36746c98c8e1b22093c06b024d1b3632386cc8133096404c427384a609ca478c6491bb51436324850c810b01a4042408180d20202300c60111e1070636881c08fcf103425647c58fce1f120ebc50b03ad3ab602580f300663aae1d3805e9d530a6c07a8267017110c601e83d108623a9e28083849cff11ec73f4e4f86d6393a752c1e300b923f61e888fc98e331c4751c04b074e0404750c03500bd3a7e23b887a810701a471b80f706c60614461804f040e020a3f4c20705351f1e3e387e89d3b0f4474dc42507093a6627a8e978a76230274ac6b30b153a4e080818c9d2300dc1e884251d1f0eb41bf40498ffe0122746c39700cd3a2e1b180468e5300e40dc40498e5201ba023c04700913a261a9820d04950126024829a9d0f388c2aa40678202078c032c065002a019a742c3d1084a00f41bf4e83879a0fda0dfc67b093d06de0df801b036d3a06034804f0422020a0bac175053539fe23c860e9cfb12044894e7b8e361d3a489c71312261c523a5c7ff0e9539e601380be9cef1ffc3944e75807a0e02739cd8b0cea36423ddc7bb0fce1e4a738c477095939be09b81431aad39b633486ca957b19ec2ab4aad957a2ab436e8abe9c2338441174e6b800a07b2734c0451ccf00cc02e4e658d7a084c2cf42d984aa0cd416c4e63939626fc36e89c69cc303dc0c24e5f8312061415c83689cbb0ffc30747ed8fda17ca72dc111001e07c272cc2c718a5395e1638d549ca300840dc4e4f805e13dc38c4e4b893a391e3dc87a892071c4c481859e8fe31f54706473b8fe21cea722c08b02211ede3fc87b69c83071c10b42d784aa0b5a715c2c10535387623b84b09abb34bc1e44d3f8c1e38b43384d2f8a9a152c30747dd805e01bc39787c70fba3832681c3cd07e532e636284d696c717e430186ac910b0f34442491f8ba6247635d859e923307ec51a4917894a0f22489c6270d5924461e88e2a921f199416b490b89ba127a484c267017d241e468818a920707f41a0822e920307ec4c5477d8fce1df2398c7810e6123fe09b807091fb109425647b98ffe1ee247dc47709ad23e60348045010123de1de88f58c96191c26948f3874e3892478c28b0c161432477c6470ca60d1a476c05111d123ae0ab818c912f04c444b488f8262223a474c39f1c49239e0fe81ee8e9b1f9c3a648e58baa167a471c44309a5238635d84d691bf00dc03148dd8d121a5430748db80960e841c948d9842a168a46bc65308d12326464806e91ab10b405d48d38cf6050c2ab8de500e123461aa83650535233e1e088cd84b2095c01448cb80da23266f28556918f194c38b47658f8e1d9243fc02f10fd230e0b5816f053523060168073117f37942aa48bd8f8e1f7245dc03d070522e61e184d48b1f163c1e442798c8e0cdc13c46cb8c8e1b2a45bc037075a0e0a45ac2bf03cd22ce12980af056609ca16ac25505a922be2e983f6915b099407a80b8915703dc0c648a980d601a4450c285050205e244ec845106121b6398853b0f021e963d283ba906b1e3c3d44817805e01bc409c3e70c9b1cc43c087b085ab0cd416a430786620da2072c83301ca1c741e283c100d6005c011882b0e8a1b5c15d88350c9a0cc41b483070962205424b8d350262227467d881b02fe0c0405c474590621ba441540e586c219041e383c1106620943a2817d102e204c1748823103607ec0d785790e1620c4072886c9027205c1b083c500d601a46978cb901ca057c4188d5f0e06135a3a2c82b10660f141e084b1102a125c1758d5c81cb184c31e83610c82209432d86d100d6041c40a81811026031c156864f0fea1fec40287d110061d14072809b02b6122c163867e90db20cc0358d2f05d2208c40d81a1035e21b440c489f842a074c2cd489d902e20940838815060f0c1c40d47d78ffe1f5a14ec6d105390b2e315887484a3094408382ca901b0944165480b901a202a44dc47502be043244bc08b0219224e437806e8f1f1ffc3c7471d98da0e9c38e48918e4e01b2447c08b00da0434446c7490e4d21fe43f806c911710a4256487f86e221be39887810f2d21963e087fd0f4d1e263c4878b1011217607d805e8ed71fe43b548518142097a3bac80d0ee9210619c8214907b06a418847cd827233ba3dac2ff1c5d1dc601180170ee11d0619687408ed3218c36d8864861711041c8429d83820a7418588490fe51d060e3823504290c2e14e830b03811c7600e80170cab040402f430b856e20bc18584e38c8a3962185c83d10610c26489891d0dc2241a14ec6550382009400b87b504820c24182830b053a178a185c6550f6a0c141848025002e0a7432a87b5060a0c2c18482fd0382090415b887f05be0f1c1e283c1004a005c2f583e306a2222c0f381bd052e071c0e5862f0b46197c36586a5096e122c256888d08b61c7442988ad049e138a38ec25110a2208c271c2a50c3209743b4871d0e821f34271884110de0274072485190ba214427182a50c32))) (q (q (ReplayFast.packedGroup 6 0xf2c7195011861a22ca432c6331165131e1eb83e510ca131a807c3db07d21ec403d500d8a8a15fa805c65f0d95242e237890a9f9b057c23a8fcd00f1402623b83c8a00f17442ce500587b216c41f4500389b60f92800c40b1ee93ffe33984aa9f773eec75e4ffd82e2062a041c15501053fee1e1857c9ff3052c23e84ac9fef0f0c2564ff58832109c7bb4ed7886a3b5a7f9c10301e20a6a75fc75b1cee14ec3cf806f08da001475f812a9fe31d6c73b853b0f3e01c4037810b000a07c27f7c3bb0eba126a7f6c14702d23af27bac5830afa19847ba4feb90d206da7f4c17101013f9e1b3818c9fcb0d9c12647b18e721ec27f1c6bb09b13f8634b84aa9fbf13fc0fa83851e3a15f27eec4ff0af9243e75b804f121d3f6e6f2806e9fb319340374fd782e2135a487c90f041e230c1b181e104853f56016806e9fa70fa479dcf3b0f513f4639987609f9f15142cf4fcd8e721e927e5c08d05353f2621680be9cd303ec7344eeb8a761e943a8875f1dd53f1e01480ab03793f06275860e8e971d2c3ad8eeb9f8204323f0c53b1dd615522a1c5430fc13ed62168fb49f8b080c03e4fc38a7607b27c6c12b1f1a049a030c04b072601841c84fc1801e07b26ffc3e11bfd3efe25884ad0c6219843074fbd8cd60cdc3644fbb866a04aa79ec0311e793ee63e387369f6f10947dac39f06fd37e629c8df89f6714ec2ac4fb187ba1dca7d7c53b1c1d1fa604087e91c293eb6159827284230844109829a8fd30ce43f44fab806a01146fa4fa983fa38527d3c14f011e04aa7d2c3c9025619b416b4fa3833e00a2484c5a70a72155207ec0fd12113e86223829a9f3f0134027829a9f170f4c7c5417582ee05d27cec3d3085a0dfa7cdc021037537ce29d81f11be601c271ec0331c793e660a7888e9f2f03b414d4f9580aa0a6a7c9c08f006610a407d80ba9f230cd416b443f887e102a79bcf3700f13e3e2a28dfd80d637f27c6c3350f153e2e27f8f249f1313fc75c4f879ef201b27c2c4dd09353b264378ec89f07057c31f4f8187be057c03e4f7f82e223e27bece81118623e2752c1011d493dee0378f7990de0dca7bbc5491eeb151c307489b811604c444d4f73836a06e427e82729ee304040c6835306c6011c7524f6f9cfe183c2a483c89edb0f4c1e44f6b8a821e7a7b4c03901753d9e220840a91ab00ec46a472987a61ca27b2c45d03193d8e220809108153d8601381b88e5313fc73a40c38e5209ca05ec0c3003202f27afc89306e13d7602886b51c2a081c46183631eb7040c0c64f5187aa13f427c8f509eb31a2c3074f5782ca021a7aac4850c1d3d4e34e8e7f07913d4673f84b1095a1a2c4404f258a8a07d47924f4f827e104443f4e9b807a3a6a74ec03d09fe3a727a6c4110149017e01b805e9e9707947344f498d22183a7a3c3d51e8b1a5c2bc47d18e5e1c9c38d87330fa13d0e005807a9e830f4c1d084ff1c653cfe01b810100bd3cf620883709d1307d47444f3b9cee01c279cc03d09fe0e1279bcded00e53cd638b87151e67197c3674f31866e19ac3674f2f89d61432796c3bd10f51bf637e86a89e5705940ad4f298102013414d4f1f87a600f478f4f278a8a3c962e8857c9e471d341dd4767806a01140f187669e431e943a8810c9e3f13fc1cf83809e3b15242a38eaf883610ac3074e89806a17440f182471d1209341048eaf1bd703fc6f54f1b8896037a3cbc7971e331cc40364f17888e037a78ac03503c63c4e02587669d1f00dc2168e8e9e2318c43544e238062388a02fc3a10096017a787c6bb09a53c36045813502190b6633782d89e170a6c784c0d501b200a2783c16702563c163c584b09e0719cc2ac4f0183b208b277fc635086d3bf633a85c10ab53bee2a884a09bd3007c02f407f9bd201fa77cc04b005123861e188e09def19d42e085569deb11441c84ef388860e3a778c1ff1de21cd403d4ef18eb614ec0ff879f002607b2777c53b0f3d038607080a49ddb04040324eeb8ee61f52774c80f03d93b9e023805c9c4715547118ec88fe31dcc3f8480f8ebe1e922f9c25d0be6203a772c13900e13b8e1b381829dc3051c75e4edf8e4e01c276ec46f0f493b6e02881fd010d3b660c880289daf108c307424b86ce17541254ed58656060a769c13f005a01ca768c03b07093b3e0a3888e9d9b13ec280860e9d97120c4704ec988220dd2763c3670baa3b1635d87129d5300e47544ec18e9211c4760810c9d871d2423881111d8300443b94e4588e23912752c0351d493afe16281f09d7b023c0934e8b86a63a2a75dc0511d6d399e0798e669d730f4401d843307093ade1078e149d6b05b414d4eb38a761dca758c4750c7d3abe745805c9c6303ac07a829a921f083c04248f3840a01ea447c08f01752016037800100f5200e0ff807c8fff19ac19b82d68ffb057c44d800900f11fe601380b88fdf14e4101858a8fdb14ec0ff87d180f6002c0f6471983fe01ea35ac0510101193e0358e3080c301140304643805e1c6231fc02d111d0d1e323834686e30dac1b8437586d60dd21b9c36b06e510ee321843a87f7190c1fd463d8c7a193a12ec63f0d69093e127825c84c3093c130478b84aa243a3c0c04b11e51dee3c5877a8e8f1e2c3a345f38ff217ca3bfc7810efd1d7e3c0875e8ea31e043a847398f021ce23cfc7ff0f3d1d4e3e887528fc3) (ReplayFast.packedGroup 6 0x384c64185a507d643543d48d111cee03cc038812f0272050c87c4e1389b6384a87dc14300e11a1e3498686a1ef1a8430750f580a200a2877c4470a160a6a7e8c7191fa208b285dcd2f20110bd61a282f4a03f150480f46878d0e183a2f1c1ff0459129e74585e480c301447458bfb17fa405c35a8339074e1e041c8839300c2111c220859303a600cc14d8deb00ca23c415b82bf0bc617942fc86030d9e11ac1f98711094e10da745ce8b19053bb622190ba9d173a2c1cb8eeca1cb11c48714e479c8e127a745d0ef1b52169487b8cd707b60fa43d487a71cee1ccc64190ef1b520f6c8728bfb17fa43d401980f300ba00fc03c815d1d16060c0978070a1f3363c6a4826b011e41a287bc767190543d67ea8d10a1e70b0427150efa1de320a728c0151ca143c601084f1072543be1d78eeda1ca3bb2876c3a521d7012c1c950e993da14d44b550e7879a2ee2872c1e31905384e3c08db491d7011470a474f84060ede709807085eb19e417a43b586ba23aa008c3b500220edc87182c70e9e1c6c0f850e3858e04ec08850e18126058c09350df84d606d286ec15306c20c6a86dc1df032206d2086c139021938267048070a1b3078c12650d789fa13e430750d5a0763b4a869c1710886021c1ca84d903fa1414358858ca137136c1eb83ea9ff70d841ae85e89db70ef47fd4e75806e0e0a693c67b0a72232a32ec1911d5118860288507072517ce1ec85ab07d5162e1e58e7489d30f641f443fd87b60dac1f487a90f5e1e9c3c7879f0f8e1ccc1b883730b12162c03e83fd0c4213a432e8329098617ca594c399165241f23a6c53b058e0eec3ce874d0e3604440079034821f1d243ac810f03d6057476d4d1d805e0dc2658c42521352eee1ea83c30abe12ca5dcc3a307e51f9e3398552882b1f9c20a83a31a391f9e20a8d1d1a062ee23ddc12f0fcd126e1b887bb09350136040818b009a013c4684bb9882a34745dc8bbb1a4e0f7c6588c49074a00d403050d18bf210da867c1650d69433624f90cb9e321efa5ddc4151a3a2ee45dd8443074638941c7801500aa432c28686090bf243341e58436a19b18242fc84eb070210da865c3a31c4a110c858846305823e540b984d521930ef41f950c7812e102a862c3cf0bb20fc2861c0511c49415634c857a86af0d5c0f0824c9fc34154038473f88ee17be1ea8fe0882b0f6c65883e307ae105420bc1710d69105668c83d91a4d0fee20b85ef082909de151873e81d303341fd40e381d209dc07150c1854a18f27cac0531f2942fe14a81e6a17b1ff43934ac7858e2b1a85dc47709a542de3188633216d42e609b87fca16f055407b80bca16b0ebc07d846aa1630e8c85850b3804e006c05f4e79807239e40de50b1888611823d6c7ad07cd204e409806ca15f01441c850ad8b8a0fb2855c945127e14ac4964f9b802a3e6a854c3d90b6e0fa2423c84704c10e161e883849f2304ac7c88126a14f00e405f90a5804e06ea84fc6930d3a328c318909f0c4e0e9c2354921924224c40508938a1470f6c1f350a188fa3b8284fc69d0d260404651509d827a01b284dc3d106f9426649b893906de24fa84bc1590179425630b863ca1273b345604b2f934e271417089b4958300f41c24aab95822aac51582e1145d2aae56082e305ce2b0a553cb2f1556145c553509183ea403283ac08b005a41d40884ac1945a2b041768ac6a11f055c18b4ac9a11e2b4456282e11591423e8478ac705d22b0a847c2e505de2b02846c0d102f1034e06980cf0051422e0aa843300760302844c02f00dd421e1ed807aa10b0e645b8508392da14c44fa508182ae41fe34d84aea0e741cc1eb83e88ffb1d2439983df0ff941f627b839906e541ee2e6900ca0f330ac6408f83187d3e1e0178f86a0ef035c01450758e9a1cb4039480b8c92191c2d147cb90161f2a839ccd520e30f6c1f44b29906a0fa2552cb29154941be1e183bd0b9a15e2391c723101129ae28f8a6aa0db1dd44004b2f8a62146c59745198a3214bc2998ab89ebf00bc7af506b8c92191c2cd5069807202e2833c08d01713f2e1b5813d10fd190e1b58642965700e405e80bb04a63f2a594cb29165614cc2928ab496572ca455d852d16952ca629785350a522aca552caa516562ca42958b309657149c2988b2a954b2aa45558523154941961c3846aa0c7174c1f850618a720f643b9505f8b860faa82ec3ed0aaa0e5c27a8382a0b71aec4725059827211c40865057827e3b4c82ace090939414e23783d70f3d41462278390896b1cac3c88371081a12be25783bd0969413e19c8216a06f39dc399903700d9413635984caa0970d7412450498296376a823c48302d21352722ce45014e0ba42504f0d88e23c323bfc77f0f7d41161b0818ca08705cc0c5504181ea0d8c0c6503f8f76127281ec165010140ee32683ea9e0f3c1c09350398e5e1cdc0379037800201e281ac53b03e140ce41a8370a06304e4817c02f00d93bee77d8374a05b115c1c84583888a06d22bdc57b077e160a815c5930fa7074c28644e781ce139c3a387d2a053120c0945027805223340e6829aa04b198433183c89f3b00ec1cf8f9ca047005401081bca043084c0b78084a03f08040f7501d88de1e7280dc61d093219fa80cc179202f014470a48518c3a0a9c1778850a02b1b64191c32306910c861908348a027)) (q (ReplayFast.packedGroup 6 0xdc20b7c20b02de021a8d1c47108de315a6e6c3d907ae37328d0c4db09c2327a06cc20f22c640842a285d10b3e0364124860706ce1b2a8cfc4d108c9467632483949edf0f547b750c3a186324a8cdc3d50af20f0c255519988ea1dca8cbc397218546560db9023046e38527d8c46f0a823ec2251c1e122bd127e24f84a307620dbc1f3519384a6095418c519184b20954095441587b210528c7c0d501a241a23bec3990ef9463626f83e6a29f1a8c0ab802f229e01ba8c5c14b02ca376c00f8080a313079402e5187872e0fca8c1c08f029a460a8c2c08f230700e413580c0a30318dc07b8fac9eab121c7aa517f808a21728bec48521ad45ee27a83990c8545e64498374a2ef157c1e4483586e220d41f65175837a45ce01380f720d145c61de916f878616028b6c3971c4945ae3d4909aa14300e423e808f214201ac87081671db23aa27b4c40d01ee3da28b4d06908b603028b3d03b00d94596220860ea2c705c404251618cde0f228afc263036d401e189814905b93ca64618f2881b3083c2a290071d6e167c1238249010a036419e82b71bc5457620c84b2a2b7192c06d829aa2b31a64805515787aa1a8c0ab8e1c9d2b0f7474a515586c6093283ac373106a44927e6c26b036d1e2636c87888c330f7c7e640c98c32032280ac873202920161ed8804821b04e408642a98dd60aa27c1c4751f0540760989074954f0f5c80e47ef8b5a1fba008c0130021146628c8aa6a00f083c8034f1b80a63c6a7a7c36b1e9d0fd61e583f4a1b700d486d443f88fe10fa7dac03b1f693b2e0b48eca9d0f3a1c1b950118c664042504ca0713961bac5045151a2a20fa28a9c3972151030e06181b6911f01ac23e83c8874b012c1d2888ea2a320d41b94f93829e3e4a8a7c3990969453623e814b0961452e196821ca29300bc8a3c399228b17248a1cfd920e145061cc8373106a401289fc3992009132623784c8a09b13748264da18072368276ac14702ce3b54889513d86b2063289dce31017144e61d2885ca26f09ac05e5135806603cc76746af8d5e166a899c16706a60622898c4eb11e144be1e58fb4a1bf0ea47425013873e3a127dbc101076924461e8843312223c9e23c847b21253b2601c90de9beb00bc7648ed2965316ec5944da389c20faa6d0c26b1db2367e71890689b330f6c89847bb9a3a1eec8174d9386d621fa6c8c3a11c650d2638d834887570eac8094d63800201ba684c4770955333e0a482cd02ce049263dc169090605240934bfd88de415a5f7c7311da5070e0e18d9317fa31ea5f6c3cf1f6d28562488772911f00d46fa43fd8bae0fe20e1d12f0386364479f8c7a838700bc5f681c3199e0ff403741c398f6223c3d481c314290ff6017872b0f220dcc5f78d9917da13dc1fe81f51b412fbe44787a918f644943c08d9e97db223c3d48d6318f62fb466780451fd2367c1eb877c97db223c3d485c920e1223e73b888f211236421fec4f5005e2fb45f784f71b420f547938da30b62150410283fc911f31ec4478e911b31223e73b8c7b1da63424079888f00be36426a0c0f300bd223e63d8e771da63424019878f205e40c468e812f1a8210344474eab80963aaa32ac0450ca944c62dd83e8a25f31ec1cc8f3f1b211fb63d387330f521d6c3f6512d879e380a895c3cf07ed44a61e78bb8a24f02a4014512587ae136c1f34a15a00a368a051c0a314290fd61ce83f4a2470f64890cfd907d1447e1e5911d87520fca7f6c4831fd9446e23e814b11f944661608866a22f11bc25047ad893a0f5c3ae87aca22b0e743944fb78bba0fd279cc3d31e710b661e88fb68247048c16c50c18886118a6f7c1ff1bde1c6221ec46f1f61070e0228eb68193032486081c30879444e04781249db3015476c5111827e04f4639510f86f6140c1ea8436a02b1b3413c8331062d1e2632c87892029442e034910a8cff196c33f40e9897a03a2886c639016a3eb2432c0af10c9442e19c821ea2131fdc31e51078c2618f271cce391001227e1e38069113e086238fc0db02f10c8606382a70e3e0c821a4c72f00dd0aa6154861305ca196c1a487898f1219f2882c6192181440e32d880ca2030ccc16e50ff8666167a088c8bd1c75003e3ac874903de07ac1dc800f022143f631e867f0f831f043fa50f98f8e1ebc1f550e391ba1c42446c3971ebd0436238810d111a01c243cc84d0a62218a184c879061142462e890908efb17241f442b5856a09ca17bc137058e01cc17b877d0e5941ce1e383c103ea15fa42ac85510c5407e40c853110613d2e1e283c109592196035886502b53a2e0ff871900fa002c08381ea90cb02bc1e283c10566055c13988650c7212aa183c2bb0e060c1a73dc3a307f12176019885c9c271afc0b984d680c301846418bfd875e1c1e0808706900718a443a470780963a82253c471058e438c73d901e80c301843c08c8280c336a47a580611c26320c2d28db5094e1c9c3d380711faa0fac839812f1a22137c1cb80f31b7210a42358707095d129e6da8da91e96335c0308e13094e320c7458d6b0b4a2fec5fe873321f239dc3d483eb20e6137c1cb8db900960e4c1c8850b088e2344401815d02be220c0a58d48a1f307fc4024f4b9906129c5fd8bfd1efe3df447c8db501fe05740b28d4908ea18fc7a58d1080c3320c1ed806119ad384e6d48db11906) (ReplayFast.packedGroup 6 0x1e541cb8d030da200bc1b685390b5213dc91f87d50fb21f7c3d187910e623a541ba8073218619d424a83f904662b7441c8ae29fb7051c9374efb87460e4a6eac795072e1b441b7854f202e01441c9820f112a17842dc91e28f2b00bc27b83730f2a22f42dc8df69a5b07cc25148efa2c6082c0b892131fd2013c7f98f2906c63ff23eec4df07c90dbe72783971fb60ff43ee8fdb1c9e0e5c1fc85a506de498c27b8efb11de34b47568ca491df3f6c727839707f2169447747dd9fb60dbc93190e70fba3752477c4f725010dbe7ed8e4f072e00bc1fc85a50bae019c85888ef0cea13dc2ad87d90fbe22f43c8873106ea01cc206848f025e050c09c836f18b648ec8c28c7886df0e5c1b585390f3a0f841f9836f184a0ef4941c16910f523be8588e4f072e019c7ed83f90bae169401784f7185e325c29c923f0faa1f643ef87a30f221cc41ba8073081a04bc4778c9324ef081474a50b1a1ce3f6a477c3f3077a2de47798e25088621ec85881d508c6134c0bf817311de49da8edc67523b54a0629c92610aa9476e93091da86df30d4618836f185d49ee1ef877286df0f741b74fdb9126393c1cb9263005e019c7ed927aa4ff07cc122527da3ce1cba93ac6371f593fbe3ae84a09e4711d4791889a86df19d429c836b09ba11bc21e8fef0faa0dbc93a527b8a7632442dc8e0c9d4b078c7288ea4a4f310343399204a4ef2dec92d829aa4eb14e42d48552a4e749c40e145a18c8e16828fac26b23e90bfe27a840d1ec206dc90282ff0255006e013801b01811ec61ed90710f6201f2938c13d02863492937c08f1d5147d68fa8ec8a4db16a429c8677027a232a935c2671f2949a60f98fcca4cf1034767524386ba490a931ce4f1d1a498a932c6450c8e1c523eec5390b4e1f72931d2630b4a14ec3ee526391260d9c727839724b214ec9308b7716ea13dc70685590b4e19cc92f8c8ea4c300bc7ed525f8e2e1c4c32986bd1f2a43be1c890ef0725496e92d818ca4bb3e54712525b81a2062292cc5df07f146be0f991aea4af194c14d5255805e494e1ed8b28a4a30bbc4bd4893805e224c017907ca49f14e42d58554a49b0f84925c2050fa31f4403752499eaa04b27a1c06f0e5e1c9c38d87331e863f0a819d03307d1491e07b87f8a48b3d3c611524383e60932693c1431a4d003e1638137001e2242920ce770f1e1eea03bc1fd02ba01da77dc02f027e10447118efb1da5220621388809df70ee4396875d0e561e4477d51a5805e12ac258840d025e46920a8c47d02a212c291dcc490822325a8dec26b2379448e098806ca0ff16ac8914f7980e613d47bc415982b241fa3e5c7cb247635d49208cf900a2393c1cb885d18c549063e5923b1aea0144727839718c6389447c8d7302ba05947588d32a47f14e42d38e0ca477471491d51bb829646ea91ec3610292061a91dc7cb2446323291cc429095d0bf619582fd0f1548de0aa84aea41703dc214920aa46b04fc33a88caa03b11d480e40fd807203f27bec0451ef948ce7ed8df8a463064c014522f84a602fa8e2c02f1fb301bc29fd1c50e5d11ce29f84730ee5299e2958a668f970e647ec44b98a7216ac037872f0e4e39dc3e390610f52161c25c83ea84bb09743e584e4a43b0f6490e522b81f6425a7ecd2231fb2393c6344fd99c9e3f62902c157095d3f669118fd9005e48aa7ecc02f0b923f6402883e907ae481464d522d855e0a6a915c06f1cee1ea48548ca0a4470e9c9115229805e2ca2913c02f00de19343be522580a20e4c80b81d3209d099613280bca44700d432a522187ba466290fc4771971487629c8588a437057435a521988b6063290bc081003e02e41578182a42b099c05e52138c96191c26c47e186d613dc3f052118f524492907c4750f3e1f8a906c05124093df607f8f7ca417055405d520382e2480a904c0f7226f054c89b52078d96168a902c44302e213641ca8599010d400e1eb9002a4071aec900c44309b1462688682730c6612ba07fc03501fe46228ffc153227947f61968368a3f7191423451f9865a085a8fbc673095d47d60139068a1770cc43664543883a150a84bc429212d1a4e34990baa3e719b416d51f18a160e522a1c091087d0b260c984f284fb09f40f581ed0592150a8f7c05123db110c1ca51eb8d8219c28f4c0c10e9b009c0de40f981f21d328f3c8bd0ab547963ea80050eb23f0a8f1c4f713e947863ad8fc2a3bf094c12b81baa3bb116c25551db89ee156a8ecc52b13fd475e4ff89fb8a3e27ea8eac25304ae17f430585030375474e0f281df053547460a6812aa39f034414d474d84ce41a209dc47102761d328e6c333042d46e62a091b8a397009c0da509784d6425a8e4c2130109471e8e38085065e0cf438851c786760cb438851c5917a3eba8e1c1fd202d4706049812ca37f1f5c3b151bd811e053483451bb88fa04a2827c6b5209e405a8dcc2010b1146de8da84ad0d4239fa8dac4b1095e109c73f4fa788fa3e9a8d9c069008a00d44664fa383663e8a7b0c0191ec146c60f08267036d27ce4f989f50a2e27da8d7c26b02a646b61ae831aa3570ef41e1857e8fd3013c3f451a980a21ad40b587e8a34f19243258051072940fe0b2812897770f542bd8bbb0b013c16208903f1e79376e09b813d187105be0b2847d0296376c094801f02de3c128d2c07310de)))) (q (q (q (ReplayFast.packedGroup 6 0x3845fd8b83051a4ae40708bfb07c62e0c1468ba107b62f840ff92c10ef90a363b387ca826b0954129835d03e60c42070c03d05b24b249668bd5259600f4145828904fe0a3460a84711df22edc09a8ed30e4e1d243fe889718360574070840d073e3cb41bf40e1a5923054145828d051209fc77c8bb7259a2f54769872b0e7600b409a808b01c24b2402f8b829df300f407b8ef8a59f26cc4d282e913dd4b36964803d00d629445c152c9807a3d04957c28b04fe4abc96481f503cd25be28b853112dd4b2e9638ba11e822d72964c25704a613fc0dd52c7807a43d612b825921e94aee145827f04ae4aea87ac06921e94b160b4812ca587095412986a302ae0c625fec4db17f9233603488cca5831ea43d38e770e662012807d00f0002450a95fc1f9062512d60178f8700de04bc25a52bd807a07e495752bb84a6079c0da49ad84aa094c4d0c9a1135a0ba44e452b98732096a81bc7a9206e1e9a95bc78117f14ad63d385f2a56708142a087d0a56307d472a52af84ae094c27f81bc9cab078c72a4fc987aa381a77cc25304b23f22409c02d1025294612b82591df1233602288cc948f29441748a46a55b26cc4d282e1137d4aae23e9190a1cb1d248724f7587aa3dd434e857aa553379492752a787323202781c4f51e0612aa952c00700e54a8e01780730e5e22f491f51d1811e0b448e844ef89de1432950c33d01094a6645f8070a523024406047f98ff23b22947c5a70aad030e0c880c2a3d3152416e5189856646228cdc5db23d13fd62ed8ff49fff1fdc3ab455387a210c401e838509ea13ec2a98e7f1ffd3fd634b83d523363fd42bc415187aa05423f3c4f50fcd47a634b857aa26716c486a50f7811e4742850cf7723493fa67f481f523a9427e01b83ad0ca9233601b88cc86930d240f6503b82ba3ac23e4c7510f9139f60d4831a976f2edc5da829a9cab00d47f44a8b95ce2a2c28f8ae89b2f04c469e4d079a0e04fc6cb4e178c96119241bc837026e050c6794ddb8d6627c25ddc02f1cee1e3c036837306e204bc5dd435f83ee0d7a657c12d024e052416b435f8bb60d7a0a8c6a302a11a3e34790f6966317fc72a4b2d85de28e2554d03b00dd23960a9826b06211086210809101751a4e1358692918f14645988b2d0a3e2aa2435c943126a1b8c4a447ab87aa21aa367cddb189e04c461e4693807247a217fc4f10185096e78a87ab04b6393c8588ca105ef175c73d425b85fe1eac12d8e4f21623234017806f1cee1ea472791430b8a16946508ca3192a0d9c8928c9b08861aec73e8f0e84b7393c12d8c4718ee323409e802f00de1cac3c883731cee1ea47af840d1c9e450c89f85c50a4e143c6508ca306ce0bdc62c814b08fa12d4256909f077e1b3c0959133125a250470b818c85ef00bc0378e770f5244fc7c1800f03fa0bda12dce4f04b631da17bc02f228617142d28b871706328464d8ca308ee1a4a12dc02f1c9e3d7c2068155118e48e407b8673017a096c17b48c7970e2e0c1d28c588f573c543d546cf8ffe19943c586a7041a23921d2c15521410bfe17f81e30d9e231c1d2802f03c6490c2d291431c9e346c7a78fb71b790bfe72782ff251e4a647278c4685ff231c8738e4f25324a447278f5f03e600bc037872b0f220dcc27a8d2d081a0d740ab9081240a138c17f8a2f146628dc37b8ca285ff055c72781f32532311c0988c8d05fe3162463ce4f0f56078c3678caf1e9e3edc67247ab9c9e30ca17fce4f17062e1c94e847d21c24a7c1ae802f05fe1e443d59071227e16942e28ca1048a231c65142ff88fa0dcc17f8370a53f07840ee829a918f3eac34d88c6a53b059c16691baa3d30dcc1b884f5081a47a294dc0f7212d0566214815891170f3423e888aa533054c9164bbb89ea10345dd5297a04e074414d5245a48a30ba94ac69723354a4e122928985064a226cbc13d1b2d341e68381431a454a46623928f9e9e325289cc04b22714a361d783f8a51704e43fe5285858e4a12944c281043d4a1e0478147025546868d08c9309be3262327c64f024d4a161d883b31cb54a0614b821ea4df11dc43550cb805e050c8659268893f138433c849ea4d319e4485526383ee4152674c3d919d142c62a090b0961b2c943778b0ca49b023c917c147017148b61ae88aaa0033b6c80051e381f646f28d2c6a307aa16028cbc5b509d1399e0258e668d271aec269859f08920f1c1df8692a30b0cc42cf4fab84123eaa7bcc259245d1b3e0f9802f06da1b3c934812f1ef1430e0a68ebca16300bc926435f86be09327fec2dd06253fa6129825703693eae106829a9ebb1ea48384dd58bbe3a0a56ec12b012e183a448c3a307e11e56129922c8d271a4c8d246cf807209ac9348ec9004e064c71480c089470d7c122436f8d62398c36f86e513d905ae1b790171c9e0e5c1b78fab06de082c10782071c9e0e5c3ca86cf1a060fe4119820b041e081c8d386b500a20e4c0b2816b0c02225414d8f5d2362128c0ad46cf872e153c1cc9197234e1ad402890af072605ac300850d05363fcc2fc860306c607843678c910ca63d74832871105860c3425486ac8fb3050c09b8d4e8f473ec40a188908f2b37543ca839707fa0dbc3d18795072e3eaa3d1c36f202e0dbc6ea8795072e340c01787a30b722e2c5c48c970a7619d47ae812f11951e8e0fe836f1baa) (ReplayFast.packedGroup 6 0x367463a8beb17d20c1c7be8cca860f0c1c638839917460c1c638839901ae36742d285bb0b8a366c0e18545100a365434b8f4709ea12d2402c30718e231d41cc8f4f1d5a341206bcc7501ae3c546af40d798ea49846c68f4118ea49846c683a100960c1c6388d9b01ae237c402924f09ea4b0a402cc750fbe1cc47ea8e3d1a09035e63a92611b1a366c1d08585060e31c40ef80d709ea3cbc6fc8be10faa1f7c66587330e62080c40240d798ea077c0ec92611b1a366c29c83a1006e012c1838c710b6e16145f58be91b2232c473a83c11b2a2ea41c9839121e21434014860301ae2d5c21691d31a0a00b409f92350e9e070c8e38ccaa5873bd473a5261805e0c1c63885b707b20e648904bc38326141c5e150b58bb61a5c8d591e09dfb150483846af8d5e0852481c59b0d5e39b2183cc75075e0fcc961822121ce36545f58be9077e0f2c1e78d8d1b3600bc27b85bd1bea34149308efd1bf2156c0e18d9d0ce6174c0378e4f0e5e1cac1cb87650f2231d41ba925f081a240c18390b4a4c30f2c9308d8ca5874b0c6af512f807644ba961d12d1b3605ac88f8d8ca5830e5c7a74fc587c23f1295bc593112937a600c8de8a0af104482b4e0b827e382c76952ab8b2a0cec364522f865a0ce40c54b5b95de2c645accaef16b52c7e58f8b1915de2d6258fc6db0dc61b5458f4b5b8dde2d6a577c6f50dbe2bba5acc6db0da62c6a577c6eb16b12b9e11a82b723f92b365668aef0db22bc23cbc02f0f2e0dd256acae715aa147457445979142386a277c59703a613ba8e8c48723a1478634b84b08497083c12550e5809613ac1c94f4383fe3d0a838c02f06d611c4838508b886649ba838c7730e4e232a828c1350f49413e02791cd010940d6206900f81ee43027e0c47f09020f0c35d85cd20f615f42cd86911f81402634c907aa007173c1fb476d8b6e0f641f5425f84be05143a9876c9fe31c2c4334ebf854602841304e8d94e629bc36e8a5e96873a3475f8b130dc62d0a75fc6e10df22c82746c6f51cb71bcc36d8b1697cf00e413581bc97af0dbc4f84bc38a8e13ca5d4c45920a12e4e8f0873496c30d9c0e14afb9c2a0ce40404a1589fe00f40dc495f87aa1a5c83d48cb827201b2458c40701ae02623a8c97112ca089c4af41358ea21d7c72d4109821204d41cb8067210904d6070803d1d1a16ec16c8b79026a2db4407c53b11a504d6070825704aa094c1ae813503e6239409781bd1d322d82084c10901c205ac5cc8b5d0efb0e8403341098212232c07083db04b241c480787a9040a3afc60a8bd6821304243be88cb101e03840b590710f520f6c070825911623afc60a8bc2919716ec07048b181c214ec1ed825920e2234c3d48e771d7e30545d48bce8efb03840b5825304b22e6429d8ba50b7e203c5cb86770efa04f40a18b9121162e723bec0e11c761f7c3af88cb000a00b45ae903517220b1c3be8b92901f03842a786070bfa0954129835d026a07cc0ab86a506250426070816b04ae094c1b385d5142a2e6429d803d0b7604245c9880f172e04d40f9812f02a606f474c8b90901f095412982c7026e2c0457d82ef1c76232c3ea80050eb240d2084c0e10b7614ec45288b1173a2e7c80187a90fae414c71d88990cf607cc5cb407987b6305439a853b00de01c40028001000e01e40838109101e40d250ac3db01c205ac5f387a90f4e39dc50a8c15175322941298259178e422c7ea8ba8942b1f5c73b80e104b23fc450a8ebf9cee0f6c0378071000e04bc75f4a1587b603845e7853b00de16ec0388557000e28527f8c3db01c2305673b806f000e3fc25f3cd9901c12f8602883929077055407b8be08efb00cc3be481f84aa09640b2814702491df6129825901e648ba070c0e10efa20ec5f3881f182a2f6240fc397210a207c0228f7f207a21745fc8bc7175a3ac40ae88f8903f4214110828b05122e6410a81ff103e00d45284bf58a0a46e25f3c83b0efa03845f3802d16e24ac45ec85c922420f5c95b4be7975a2f9c5fa8b709837094c12c883e97eb094c12c80f3183605548344be784a609640018b7101e641a4097815302aa051c0388be717ea2f1c87287269e5b42a42db87a922421d6c77cc0051bf5306e0378e770f522fd489292b697c310a405e483b8efa20ec5f0839918363d3c12b8253256207d40de803916c1306e60d877d10762f841cc802f16f20f540378e770f5240147928b8898371df4958883a982b4ac48424be18efa20ec07084f5005e4ac48428f7a9163120c12a8259258920ee45885c910762da25bec6a3240922c641d877d11620a2c13f81e716fa2f5612b8253007206ea5becb7d051609fc0f3839904ae09541298039036a07e42b48573134e26d450082e9172e2e8e017914296fb00e487a48b190762df445883992242450c5d583d917452df61cc88b12242450c1eb8b5d241a2df25dbc1f925852eae145904e916300c45b0483b806a20ea452c14b255521fe2a283d5201120ee3be883b10fe46cc5ca487f90fe01ac528487f8b920e64017825704a601bc890872f0e4e1cac38d87490f220dcc27a81bd03f246cc5cb8b93026e4a1241dc25304b220ec07980b91ef204bc206836b073221fa41dc399051601d4144821506d6094c52888a517560e9c08088b11076028404e887e975707fc5d548a594a20e9c452477d87c6)) (q (ReplayFast.packedGroup 6 0x1ba45a842418dd2373a059c84d0482091c06181af210602ca426c0b3048208e442689670a6227ea4b3c96f12e12136196864903a61e522fac51b13f91486463851916a6148455d40b38bea263412080c3033606bc0fa823f105a29a45528a5b169621341c580b2909b030c5068b0b10d22d341758c770b722d822fac0c3116618dc4fb42418352090406182b304a60d4c6f189f281870acc06181dd06a629fc0eac5f5028303dc13940c3909a13d4506835302fe06040a083bd025207540618ab312cd0fbe09e883683ab0acc0cd81ad047e296c324879503aa28744328028818705fc1a984f50566094c728808114fa0fbc2fb80c3166129f652d82470c92074c7d5821e87df11540a083ef047205fc5068181077a04a41b3835309ea39440c0817f141a0acc07b827310d246242fa879514fa38d20a0c18106ce05fc1a984f5141a0acc0a0823f047239447b0812501ee09cc43491890bea17dc3ca8e351566259c22a83a314fb142c36484d9156a14ac53e81c318e2035c55684df0da62aba53eca1f09b229f47374ab5940a28dc4db89ed140e0bac36b81c2956714b4294897292cf274c295896690cb09cc2fd8098828313d452d83530c921e540e9824703ea06b40bf8fc7154a0e5c8868ac103020d9c42682b307ee03dc285827310d246242fd85f70d923b641c38099208e2acc4328a19156a36dc6eb8dcf028234a255ace8d0b5e17146e14ab3838631dc63880d709ee16e426f8e731679219612d8143027a3432426c4f5221a0acc00b802507820f14432884d037208fc52d864901ee09cc43485f709660d4c1b387950a161b241849272909b218c295884c95632ac4289852d0a522ae2558cab10a3a148455a4ab1956214d45a44a5d969e2d3436b8b36943b073c50e4a5b956637745a58b47169128760ea80b29437126424b89d8941b05fc0c08fbf0656283475e8e2c9433286450d8a5b098a299250dc4c1097a297250cca1b143212ec50e404f809e02027e3c04f040e021a7dfc2b3065609cc2fb82d69f77125449e8493127112564a389dd092a27ba52cc53911a5050633d8141082229627d2c455072502ce0599126838b07240e24c5f9d46317a032c101074e0192786c595042d15362a683c89dbf19d44854e298b7637da506c3bd1419205e26f88168fdb0f6c3f6905e8c7b1d6c777820100263f0a1bcc94506f224fc30a863c86f325141bc8ede838b07140144379835224b478689450a6a147c49b894109d63e941bc8e290aca441c4a34fa5928a425449c4f0d928a250c786853112593c364a281a91dbf44144984d878cce1b1a39fc3d508ee1a5c39f84b1081a04bc6c94d8186d63ec26bcc2d10ce135be7488d709a7301a47034cff8d2e12ba662c5bb18ed31b6954807097cb0efc7fb4be38c12180c2444b478a362ad2559cbe3168e2acc2888ab6968f14ac28f8b4697c714c428b852315612b9629889b4941b38b416b808f090e363a38ec1350fbd017e02f8d870f0231b207fc42924dd017e5068d8101fe33fc5f1871d17ca017c09c8f0c80bf3ccc6bc8a0d1b02136c23780ff19fe017c69c80710e5a1d7424e840d226a31b202fc05f198a1ff476f405f81fe33fc63680331e6635e45068d8101e645fc02f839715ca35ba7b5c16511f13cce07f8cff227231b2786cd390286023c0e18ccf1b2936267b587a897fb418495a4b19888a11aa506c0ff19fe05545064ae5805e03fc67f91250f5239dc3c7903106e2499c69c4a0d81ee20ec6cd8e37030a0c141578707865e0da207fc0ff1ade31b45068c6d15ca31b407f8d6f223e35e47698e770f520eb401b8bfd0e0e426a56dc4db027e204a51fc48325051f2678687c9099128367488d808e0f10341bf83d30b76362207fc0ff18d9028e383809f01451c1e50680a1147d03fe3838d8101fe34e40a58adb198a0594080818495b72b6c6bc83990e0e360456d8d7901fe34e401892531b120f540a88ff9038610347e540ff806204c407f8cc500da1c9c3fe8ae58f02361a07fcf7f1b0e1c1c6c0903b008a0404043818b030a0cb40ab80ff06d12b6e38388851b011c1e960870695b30f3c80147078e0e31b2562c4271a112b0e27b87968427084c0434683919604e485e42f189aa136424092aa85db0bb456882f315850bb617882ed15891a06836880c8bdb1a042f68682950703340b08fff0c7929fe12982b105350d3619d8f3286970d3413a834a8e031c049554a7d94fa2b6453f84c515c929f656d8a7d09762a0a56dc4bd09822b6a577c6b116322bbc58e4b1f87a2422a358c6b1163d3d1e1ea91e09e8300f49574ecf805a448a1abc1f306ad0c7e8d391a885530c7c15447ef87c21fba5e1c4f917853afe15d8ff09c7b023c7dd46258c4a3afa6d0c5db24c536760b9921e9b37055491c4c0981c230226cac1531b41363e0358fa49b1b0f4c7ef4d6180723f1a658c3c31f7d2c9e33383c8961b2c345934c77996231c41d1870718ed357e393902e9a0b39ec2c884d2996331dc6588f3f1b1d33361cf80f7085a4302665c03b01ee10b47674cb198ee0f8c146839904b635840179145199931d674090211e512fae1b28f5a97d30e5c1c84ba38b56487246fcfe10e5e39dc20688bd0f52417219fc6c506a60cfa402c001000a37ba183c3670e25035e63a810101ae017c6c640d781ae) (ReplayFast.packedGroup 6 0x185e13f828b0442079c3e58535a3be00f45b84327a1ea00d413f828b0442079c2fe92c70ba6219c19345338b4a2e0c46688eb17f607f4017806f0e5e1d9401a822d03b24752266c767087512f614688cd17e110ee14688cd17b10c9e5c1853b0b4a182c2fe8b710a0613dc0178e871562164c80b425d81c22dd42e78b8284a32dd4120c5d716d107561ed8fd0839726a417089b8838b2e945cb83451359041e3978757117a10348fb855a81d3133473640b593da27bc36989f080af015c0bf80b50d0210ec07b80e908a20c1418082f906060d441b081a905be0714083898f0e0a2632083c2ab04ea356c81481291cda0902074c05702fe1a04180830305f20c1416f810701d1071629981c5128d041e21d80f70352015c1b0817f016a1a0418182f9060a0b7c22d810682c3319409f8c3a820f094408389450a6a24b2083c107136626dc4dc89b1129e097424b84bd04ea356c8148dce820f041c4a5853512ad041e08383270396058487441cb92d214d44f140b58d0210ec02b830305f20c1415984af016a067c0d9845b02fe0d441b091bb03aa072c2728616839746ec12981cb1f2909464d789cd139e254412889368c2f12c41e08fa28a670aac49c892d128e185c4a289330cfe1f0449d452f8a5e28a452b853314dd14be3bb8a210a5e289a3bbc5350a6229523abc02f22f1072e32381ca8907120c87b47558da625da31bc3310d9517c63348e00887718dc22e879482c3033425e816084a312f40838327019a05860b087570eaa1edc3bb843b0be209423cac057060218dc22d88368ef726343bac9890a562572382c6e9130d18de340863700ae0c0441b468180ae0d84222463788be015c182830308aa0c0417c82df02fe03a64c2898f12fa26344978983130e253432d86e9203638e4074461d8f9635aa28fc6e90dae2bd2120c98f131a26444a689870da60902272c3c50051135e23e84790131072e90981ca88070f7c79141d59162026420184608397191432584bb17a630740ea81ca86530a5c3f442ab892a3eea13ac139026234920eac1d504ba041c49e86e9128d09764dc86e9136507564aa86e912b1072e4a289b7020e255a0e2c93d02831ba44a240b387820f1c2c0405b898a45bc26b40598782071202bc05700b2072c0e48fa5072901664c082b300b628340a081d5137228344db8059141a02cc4b142418cb21304194825c816728344d98a0d01660acc02b828f06d205fc24c894f0da224ec3fd87cf09ca130415980b300ae0a3c1b48a0d13761c1457241d582820acc0598057051e01641b486d102fe090424c861d05d6196c0ea880710021fdc3ba825104ea05fc4ab4251864e094213ac93b212a09d44068107129509064ba80f7056609cc31b89f90a5628120a0d10d13ba060488684af13b2016415980b300ae0a3c1b486d1030205fc506910d092e05045428b07064e041c175865b101a34f43bd9113101209cc30881d48283016424b82b30166015c14783690da205fc506910d0c260504155852b0a3e09040ea9109100d090688682b3118a2c0c5828637143a09ca0eac2eb0cfd050653d8aa1064e041c175865b0d0219fa02cc2b300b2016e316814080b346040c090aa80af094c0ea829300ae234422240578f2a09040548181016627f4713805900ae016c0d4819710b22864294886300512866416802890b3216401449fd83021e548c090aa930303dc43446179272185c4a2496f898a0fc24b3ca231452148c513494994de149c534493b85564252495c6e90dae29da120c1d5065e283412083c3125509060ea832f141a09041de892b830204a241bc981131a14a44c4424183020754197879512ce090449e892b09822522120c241141a07541978129024a007c159911304e618dc31685f9221a025c243829304a6424c43490290f2a02cc49d8fa512de20dc0fd89fd20de14324fed099128a24f44a386e91b6d25be0d0892e92770acc139862d221a1182120ca0d03aa0cbc159911304e618dc316861110d204143ca896708aa09042c081a1065e0c7450c8945127a24ec4958947125a1ba41558a82848328340ea832f08aa04a4159911304e618b423e88690f2a259c059910d065e0d5449c893d128e07ec120495b8326183a4a9c00b1dd11e5609781d5065e1e544b380b3141a44341aa80f710d2462424a896f024a04a4814801f077a3d5c4a9895b07e6115425d80d7027a34824adc95b1a2e348465589fd1a49256e4ad813d0386035c63889fd89be07fc4cb4495825e286c24a495b995604f4664495398be04f467d486598aa04dc63944c5877a135a25dc4c510ca256c25d895293f739bc06b49e58386035c26f8c7090cb12f426089e483ab0acc0ea479585660cb40eac1d50f29124e040821483a30cb40e8879481530acc05488648483136450c8a37092609024f9c05523e1146e28d86e70da629ca4efc5df07ed25be097918907dd20de7b0812487df0fbc41b813f1b2d231e1f08539249514864c782eb12f913164f889df098a255228ec6450c8e1c3228dca7114ea1b6c53c45199d1a146437686d514c9146653a86f314c502ce05983670889145e29088c70a32147429a8ab6847f3b6428640c3818608fc5128517144d08fe2988a6a818728a4537851b14d902ce8c080b3018608fc4c449678c8e0cc43ca484d8dba))) (q (q (ReplayFast.packedGroup 6 0x5ac63b4837831e2852406c3d111fa10947934809876a040c18f47bb8f1e39dc1ea84770f75201e15e82bf08d120162b08571079120064008ad10da62b3a400c6df0db22bca3fdcaf715a61bac57a47f79ef239fc1ea84211eb212ca3f4c2af056e06ea3e7c1f917cd1f0623786751f091e4e31982728e7b022c23884111e7a1e343c987490e7a1d74722437d87960df23dbcbc31ec6183a3d6c46f24f51e5626d846f0f590ede29c83db040a1f440028001076e3f0a29ac5351bf112d626d90d488771a5c7af843b09691df652080a1141d0d3e135803b003603045f38ec901220234766929f069e0b3c1884777880e0e523b5c40521ad1c863728a4f14a61b7452546e58e4229dc3728a608e431b7c37b8a648e170a0410e470580aa142c1c9468189ea48ca33fc53b157918b627090ac8c4b3be4037461388a20e52156c2ad0c2643f230dc2bb10cd185e1988e6c8c170ce478546078672473a300c61f05de093a13bc6250e4209da2eec48109a5157e37f830506d10ad631682b48a07045416a40dd81ba41da0e4c1c91bb113366c388730afd08f61ec85b51b4508e60e2823d04722dc221dc40d09ea4a52193c0331cf508f611e8239170603845ba912d021109460bc8184848314e41f087a4847b05ac0844239838a042495881e3006a47520e2c1090efa071211bc46f09b643320e2c109038a00cc1fa83268467116438b41c58212014475b84cc82132da40848bdb01c2153c21d85bb038904265b48033251901163588b5b164500ce12882331812011408480330472038463881f704aa094c8ca85651ff60c4a119c25102120114019860b0c0e17f4144827f0bba177c3008c1f0d92219c80b8241046e08cc281855f047a1444545455f95da2bac36e8ade84730b7c128810900d2011430385fd04aa094c80b823904662b2455586171812176c2af856b122e1aa230bc6070bfa17742ef86a68bcf05c447d4251821201141288233202d09462a7804502121d9c01982510bc2185c2f390851c9e2dc22f3c04502121d9c2f34617821200cc266c60104af0e7c5f04251821200cc300854f0c1617f412882410a050946022810904a6465211ecae9151a14545754109821208f40198250821304245cd823d099a01142d282050a824ac40f18e551812095c0f984f518e215543ea875903da07bc00282c71a4e2f2c4528c00847b04245ba911f008a042430b85fd008a1774305850304fe177c43380330c022dc427b825b072e2ac411e8ad48c2f2dd42ee8b828bcf01142ef8b748213042402244cd80662e2401985e7181e03842a780450442133408445e78bce01140f180450bba19fc2f3c0331711011602280331755175e4268a5c87570e8c5f04241873a2f82022c24116d200cc02282518c0243b2120c045075643b45ae824105160a24019821d008a181c2fe827f17122e0c10185d90d92219c5c6899713361b744ce4241848200cc2d28b5d1712094429c85550a6b1f543ef87330e62358c6ff43ab80661802120c0450066180413f828b21da079a022c04504820a2c13f91b303cd09061208bdb0066303c02281d90b4a2e6c12ec20307c23f441168049800201243b14257806a477a022c045006609045ba82570bc909060198240808b00cc022824117b501160198045048303842a785e4808b00cc2f28033181e011401986010a9e1b44145828904aa094c1008217151e2a445448a9b0ada15a454f8a990c360ba432d85130a2219f454a8a9d100e1c2c22f84590ed62a4c5088851152d0116019828b051209fc2f3854f01c2303c5ed8c11042e080454481f906d231c41a28a9280671694022803304ba09045cd83ab07ae1e045cf43ab809603849148b99006e233c6c884f51bee1f7c3988fd51d1e2e42120c2410b4a0114019825d0a6a0a2c1448221042a0eaa29ac1ff01c20f6c29d8f43000a00040f683b79bce421a1d5c04b03fe095401a8a51119e01ac44488a317960b1c63881f9181214d427a84f71b222fc212ec25d0b4a0114120827f0516088430b424184822da41208033008a0c9e0848b74848300cc1938c09008a16940e2803503c61df47f441c597b62e541ed922917b200dc02583a114a2233c719806b09ea2f0429d88bf00f100ce2fe827f0bae174c433824100663ccc01a85d30b9e175c30385fd21da221452885910d4a039435540338482174c2e785d7008a169401981d90cfd00ce3408033110a07145d28c17177a04fc1db41c58c0e17f444286a5038a1cbc0378fd5005e2ecc5d6867f0cea0eac0d2898e838b22f43b2822d038a07fc5ce41c58cea38ea019c6070bfa0a2413f825304b200cc07980b9025e05540a986a506d207141dbc1ff076d1a065d081ff0cfe076411687631cee3f5489c8bb48cff00d488f91d48483175c02285a50482097413f828b0c2f079c1288b5d0a6b37dc3ea87df0e661d643988533900a01ba25ec1ff1bee46fc116425189ea13dc29a4045808a12f41f191b304a112f602283271d761f2c9638bd8864f153c2e880e117b50116193854f0b9e09742a780e10b4a01144668bf1005e01bc397876504ae3ea4116425784ae094c0ec8035110e06d2193c2210b4a14cc19387cb0c2e011446684bd1ed623e47bf8e15178e05745fc81fd07ae3ac460a8bad0ec63c0473446178c1617f430b92c70a05) (ReplayFast.packedGroup 6 0x1fee315861a8fe3008c00b80b8892f011c67940879f3e021a073c2a301cd0ab6374849705590c06157830106d1097e0758056813b027430f82f304bd1eae32481d305351d662cd81d30b3d1a961e98fdc839f0a6c94f8e35039e06d2303c14f111517be34b83d50bb607d47fa857f235613f47bb84190bdd126e0ff8f430a76001400081ed1bce1c6224cc2e9145511ee40087fa8597118c16584688693192c8fd41f1808e04bc61c81f118a611ec62a8143189e48b43038c51025e011c61c81f118a611ec62a8c4d0692126462e85d90d4a316224cc3490c0e31440f88c530eb231641e785cf18b612648588c248933316c3038c51005e04bc0238c3903e2314c23d8c550936125c2488499230e0dc43d58c570d660f743c687a12436132a24dc1f118a6181c628802f025e011c61c847b18aa050c62783f3072e126c3d5c1711cc1126e62d86d12346315c26e86b30936103407b88ab017a42ec182830115ed1d660978047187207c4629847b18aa1d646264349989a181c628812f008e30e40f88c5308f631543d58c5d069231642e091da8693181c628812f008e30e40f88c5308f631540a18c4f0fe231340fc826b00721a341e78b6716ca0d242be880da1ae024441f4349805e14dc2a2856118b61f3c100818f06911fc60f88c53079e04bc0238c3908f631540a18c4f04d607e418d83190afe0d448f447ab989a04bc0238c3903e2314c23d8c550286313c3d58c590f771a6413581f921b91eae0978047187207c4629847b18aa1d663038c510d4b16f427b802f00de1d5c397849923cd181e0238c3903e244bc6294551838e181a23dc47b1d0512b61cb8e4e88f711ec62c929b16ca2d9c4888c51079a10a47a5923724de12b462b83af08da154462d85d3216e1a9a2a8c5a506d614e41ee87f088f74a6c23d83cd1d0617642e78429189a313c62e834518b600e45b38b65246e49bc256869d0ada159462b88731cfe1acc0c98ad31c4206e223dcb6516ce2444628816b225a316223cc1f921410ebe23d9025096507c6097804718720ebc62a8143189e07c42a8847922f631422a8c4ff08f114260b88186898f1034135801b0f9d11e613591730f9d1086346869f1e7213fc211895b0f9d0d3e1ed8aa883e304bc0238c39075e31540a18c4f18b216ec0f8842118ba13841a78c4d0a7638ec3f688c90faa22f46128005000e1d647e18aa703fa458c62b434f98b22d9c5b2835d02d607cc8d78c5111ca0d3c33284350d4910862dd842103e6313429d8e3b11921f5445e80050002001c3998759154e3f0c6f78c5703fa458c612442184d600e41b08b6716ca239486e86650842224c62884791d9a108c948447984d606dc3b782dc884309ac86e836111ca19945b38b6502d631441a7842311ba3b340c98be683e30ebc62a8143189e011c61c812f092e19d462e83610ce610842a891af04d6313418a82c50fda30940f8864d00de0f5c3978c570e36239c8b141f1800a001c0f8871b0f5e2a9c3b68c572406316a210c5bb1c5222f43d791af189a1db41f5909b18b60f6c62b920318490ebe0238c39025e108462c83af189a05ac6288eb907a210cc5b38b65095a11e423d8ecc88430f545b38b6501ee20ec6cd842901fe1eac319869718ae11b473f8c5d088a171426f846b08ca0e5c21c84c70d662f0c62d43af81ee366c2148f4b0842316434b8c5d075e00bc7c48c5088432d9c5b2889318a23ae401d83d10842409476643af8b960f5407f8c5707ae22221bacb3b167a1bac588428d884a4812023c131008e0a3404d86cf06be04bc01683750d46314c9028425229e31421bacc5318b22d9c5b28375189a05ac4068c5086eb224c62888fd084a11dc8408c570f763172146c35f008e04c4016813d051a31c41d78d331d22350c2848d5300de16f427b872f0e5622f43c8855b24f20dd2284c047051a04c4097835f027a31c41d78bcd17960f54347850911470e9c28390ea8a131a8c90283d509620f0c5e68bcb0d1e012c1d390eb1752142479785790bd23fec388915706c21a6c79881f9211d0a3614683af844208e4098835f027a04bc1d7488793de21664f686eb137d0ebe7db8bc51ee10a3642c889302620ebc1468859008e1f2c0169147196d216614683af06be04c4016813d025e21647488d3b06c23a4a42cce911a9235343c08d470f770f5c26f864d80de193482f428d875e0d7c0238131005a34dc1468cb307b62ca43dd428d851a1eea1d7c35f026204f41d788591d2234ea42cc12f027a04c41af83af07aa00b43519157110e3a446a383d703f2172442c8d4b20f63534444c4df1551216674886a307aa01bc73b87a921520e5c258885921ca45c2443c13106be04f41d787bb9d2234c21d7c3af229e317a1d7d14f005a0e642e483af01ae0f5c89043af9efe1eec7ae8cb48147026c20680a3056a11aa1afc13f02623154097809b07de011c6a7835f075e3cfc6a2435f8b9216ec2e28d351ab2356c1ae8da103ee1a6473e835e875f04fc0988c55008e353c1cc809b07de0e9c01681010f02355c1eb83e90f521e3c68e907d013e35640fc8a12808f04c409f809b025e439c1f78c5517a22f3c08083af030a06341ac832f008e3a82442c7330a721dcc0068dfe90c73ca47f9913c90b32f1c5e4868fa36a46dc20c868e90a3192c324838e909b)) (q (ReplayFast.packedGroup 6 0x2f9a595c16514812ca60b98cb8964f409476b4a858a9a2a12592c7ff1f9d0a768d98f7c83830a740e081a520192c2e048808f09112c1e40c882f0452209a582c06b011e00a2357c6af0b3929768128a5d0d512c0e0fa80d88beb475c29885f492db25c44b6852312e525864ba896105d2258a57bc0290812026257ac3b7192d23860ae81fd11c12b4607b8ad095e730f40a18c4295db01ac0478221038a00f40f9826b086a48c427d902295d707c4432c13910c92ba609c81f085d715244404087a52e021a0a2c2eb02892b96135815320d113ce2e18fd2832713ec0c984f2886b474476b918288433ce421a84231eee0f4c27f8420887f10fc3074adf83f2469256ac5450b9a166a55ec1f915792b4e75786c10bb925de2e8854520d625da547c3d50b9a2a3a568c42d226d2b3e01c920a958f00648524a998a922a62562c5c913d52af62e6905495770574238863e957334c467b8c611f26359a35cc6b90d0a0c1a55bc1570d1d2ad60fb904a956713842df834e9563414c8b54aad887a29f2554c5bf09be0d3a553c14324d12a9609f8c4495232a446724aa188de136c723909a8a9732047658c8689e7152c279461d8c3a330a54fce8120423fcc0264a6b94d6449254ed21516552a6e6408fed18a12a6624083c8952f07e47e64a958c8e023c92487ff1c7e460c20090c295270cf47e74a918f9636c2547c5451e892a3634e8ac49517023c71e8d8e95134094542d06b1c020f2246fc8df00e12a0e2e88a8291c3238482d4a8383ee1a3480648d58b7e13848b340fb875a03ec6f488d4884307e4210858094fb1e9c84d4a7b899e288253cc09521ad29de85487a914eb39dc3ad862494e73b6c7c64135826a1e0a536c411093929ae3fe87a68cf319e42708e47214529a633782da8277004409d46498fc646e22d0c6490b41299619886ff2015298e27f857a837f050c0df4a5d8bf6122252bc6851e912956235863508d129460a584b28c7306e40db81930c72183a524c08f007600a2523c599069929060a39112946f18e443b4a2980d6121c6ae423f880a101c703823e8c6b18d472e4a279d861e9a512cd690f963302511c9b313761b744db42f385e6263a173c2e905ce251a510ce6d164e1b2a50ed1d913e9286e016804700e50df6206837c94330f2c1d49062942b00fc79b4a13874642ba300c2ef0c0128468928d810f4d1c8e0e3859c8cfb0a1c14983688c03187c30087230cf9283e1b087168dfb191470b46158cbe189c37e42a58c2a0a92246c48d0ee5273610082051979211e14290be854b0a944239104933727344cd4a0d86763c322afc3310abd17c632385f0930b1b8c4c249fd805a49b21b9c02f06e502a606780a893c70f3473849cda5623d022f6c6270bd926e6932925e9363014486940f581ea485a4d6c3bd1f8126760169234933700f46c64991877e32c24c4c3d5216926162d28b58874b22941d2447387ba11ca4c1c0f723fd260631a910e92ef4ac4744496986560abc17c8368865b0cb48c2495b818e09da4abc631086d086e19e821a91cf239c1028201197525561418e1e8c030a7c30045fd84fe17f4433494b8cbe229a49dc0f7017d236617081c28267192414982970c8e2362018c13300611cf607b91bc806300c439e454d890215320d6c19b035a00a249cca4705c20bbc524491794562cb4517490b87a23a6a47ec06b08fa3f2247dc14902d240a2457c6b70ce11fe63168f908fef0f3c2ec83f68fbb00e413581f902a61fe22c1c8030b051ee607b842902aa1fda3b5c6c31f9d18b612c809721ad15860b191c084ab24e412a8035035613fc2b885730aca3f94630898b0b9216cc63e88af190909564a58255007200ac27f867311f624e42b08dad122e36ca2b0c8fb09fe095401c802b0ce615846d38da509ba23f22b0c8fb09fe00d43b58397119e09542e285610f521ee43168dae8f730f5c3ee456189fe095401a87b9190231fc12a8039002e13fc2b085710ce6242c1af813f028624ec68083c90d1a45f24a8c3d72319253e68f84dd1a31253669284df1a4123ee01a88cf002a23ea49cc76b072e24e23e6c5c500bd0d7e1af87cc92970e8c3b547cd8f9a343249dcbf7027e2eba47dc8fb23d923f66d28d0b11fa369a49cc4f500563dea066c0cd04ed245e6db89171a2923f6237813f21991dae47e854f01c21daa48bc13f046d23f647e8255006a15c42b28891191123f647e85710aca224401c8bb10ed7005c00a85610ae21dac1e448fd8aca0fe447e84f51be923f6015801509fe2fc45f9813f1c4a369c48b90d70d0a23f248bc015061523f623786731b5a137486648fb8c92005c2b085710792409423f90d68ed71dac1c848f98902435a475c5c5164910fe440843e91cf35b40ff8cd8919f153c45f462f91023d9a12ac62f0ae615c42b08017006a095400a84f907921dac8ce8e7e919b114c20548c593162574112897884ab1a5c351825504fe0a24452823904420da45b68b8d16ca0d1456348bf81c22dd23b5c64b0cc61daa445c4f11e5e06ea444c20d20b520fe1ef846f1de109762d6825c8f070dac3d24551857a1542254c4a91e211de61a085a504521d423a9c6650d591c26735806e8bdb1c2430d424f8bda1c8c127434b8f060d2a11dc2b704760da2314c6291d7d051688181450ea61de2400cf950729) (ReplayFast.packedGroup 6 0x26143be861b0a3606640d5929f15ce03147e7900b0c6e41cc30280d31dfe28c451582771415146e0fa85d110aa146a51ccf95072e43ba516cfa1072121562b88255114e409401281b48a37146c24cca39093228b228dc1c30b8a030c1238a6f0b32146a3bec3ef09ea088411c8aab01ae070c54e81e1033206ac94f88031f2a215406e80d307220e5c6538c730b8a29ac3ca877d19d92a761f7824503fa329c6398cb50b8a426a4c2c7f91c5a0cfc4068977160615142e8906b044208e40fa8f8b06ce2aac06b8a9d0d0a435c66c825509ea07d40da8021004a20142028be913092a761b3833f09ea25dc3fc8b030a8a17448358221047207d47c59073153a26140cc81ab253e3c240698ee2930b0fbc12281fd130a136c6394a9d872e26e2406c5450ba241ac110823903ea00e431c820d1f9e1b0c40646398072088411c81d7017245a43828e30867f1fe42a285d120d6088411c81f51e4a15ec1e08e2f0c722a740ad803923620cfc0eb8ed916aa0a6a19fc20d02e60cfa67bc1dd253e2d567188b9e953b18e43fc85d103ea15ec79283c10a8a41ac54e878519ee0fbc5aa4cf7844208e401c91b103ae3b64590816d1d512a7631c87f90ba207d42bd8e2f1db615148358221047206dc0f08a9d07de22242718cf106a64a7c679c44b02da1352678caab038617145378a4d0dee297a444c545111233661b3925b253d2a768118039037a009c8b48e248c731fe42e881f50af638bc31c815b07de336454e820d06a63f3c55586bd0386171451a4cd987de056c5aac2b50f262d0e0f08948953b1fe431c83ef02b617440fa857b1c5e15148358221047206dc94f8a9d2016167c11a8aab10d6070a54ec36724b518e62e881f516da18e40fa91b100723c941e085d10ff22c0c2a2906b044208e40eb8f951db2358414d8e311e2e15142e8906b1c623e544bb81f502fa1c7c549824d04920e540cb85992166116438a89fba342261a4b3cb4316aa2cec36f8b108c7307d48d880390ff217442bd8f2507822c0c2a2906b044208e45a5878503ae3e544b38b211db200a44fd908d1526065c54e8459083a18e43428cd9130e137c26d8a6699b3070c26f89e7197325ac29589ec94cf04dc6ad47858ba208347e786bd0f09259e0fa8b4b236200e43fc85d11e4a0f04581854520d6088411c81d71f2a2c840148ed9211a2a4c0cb8a9d08b225264b389490a62299a5a5c03922e9075e01c801f004e023494f81b504ce0a6c7d581d6964300e476c829b1f2a111c71880de8ed715142e8906b1696331c3b54a9580d6023c01c8ed9181e44ea3fcc22104722a543fc8cc719712bbe6558adb0b8a0dd256dcf871b6e36cc68a83d715b526166538cb521451ac61cc8c86808b1ac40228aef130a1b9c5904cc783ea17441408c390f26330e0d4857a997315142e8906b19621daa539c38b08d51dae0fa857b1db621a43b5824c8ff315142e8906b044208e45e18097169613f47aa8a73044208e45a5809700d615142e8906b0ff232de0f08f951bbd1fe62a282210472174483580970ff207d465b4cab9956137c26d8f871b6532ae6558f871b5d32de110823904130934123836302fa06041048f951e2e0a6a65ac7a90f4e39dc3999087000201b25a5c0970a8a174483581f50af63b6c0db876b14e708340b38b4a8ed74a7c3c58560812f15142e8906b03ea00640138093012e06d40de90d703c24a7c7d5876a8ff315142e8906b044208e40fa8bc314e613f47aa87f921c204ac3ff82d30eb22cc494f9154995713846948df51b6d329e6648cc71bea329a54ac5450ba241ac110823903ea2f0c0478147195629cc106816709fa2a547e74cb383ea15ec539879303c23d82658c1f509fa06a443b824c94e729cc2bd4c398ba2083461c4cab811e00e4110823903ea303c06080b922d211441c8802100a64a7c0da4c399f9e0cc41224c1fa4d63e8a60bc5d1041a3f3c1988248952715142e8906b182208345494c11a2b63e541c84c0f811e01ac13882671eaa38f47c68f951f4615ea600c44d07292fee34f858097f319bc16b4bf78ffe43fc16b4bf3873231825f8c1730d8a13625edc39f215d2f262e8820f179202147e7833d20152f667aa8e0697a725ec4be82e112fd2f468058fce964f0f4c5938578979f01447ab4bcd872e07fc3d84bc98ba2083c69c8085099e3f3a5e3cc5103fa003c6374bc593d61b9c4f64bc189a20e5252bc441088e295a5dec5931c2909960a98264976b19a43864bb3800604325d7c3d7244d2eb61eb87c989b61f225d5c3a721d52e9609b90bd205d2e860048f36973f05b478d4b9d82722e6e85e9030973327cc14d4b97805e0e648a187cd8b921f3252bc8510e0a17344688a5713712e5626d846f1c96426a5c8c15b07de20525c6cc7d19123d3c6204b598c5a2d62075c03904d6054c075906696db08341a98248953f3a048108f29153e3cac5f54ad589ba11bc782491d8a8a173448e86bb15aa074c917821496d335945b08d3296cf401c8d64b61805e003a5adc8a103152d661ea8b4d82962d325a9c1f922bd2d462bb8b4fa04a1faa5a6c47d1e0d2d2e592812c8eff03dc59640ff87aa03fa17ad2690efe0bd2527c6f3149d2d26023813719e12d1e016909c966f185c2cf4b199b3620ec07b84290d2e2c62593cb271da12cb60fc8ae5004e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d063ac80f9842a167a06cc0ad01f2151483584d10d8227cc25480d905361abc2bc81cb05860f046388c5f0efa070c6ec85cb07162742130c0c5011a02b404b817d028e38b42a2906b1786098442380f302f2406445480511bb215ec1ff874117a631c23a0c7150f9a262a391c0d70386137c5eb459d8efa035c0e184df139d0ffe2cc80ed07fe0e52130c0390a8a41ac5e181bb058606444618215083a3f3c0768260811b025c06281470072151405f90a7011a02440798283057e167410a8179233e3f3a2cec17d082e210c716854520d6025c5e1859b0b3a402c130c261039631c2130c261039726840e582e505de267a130c26101ad167638b86b71e9114be13f81e717a9142e45a8f9b175112661c58468818b151406283391cc1108e07b81828613250c49f85271259066e3ec8c7081f315148358bc307a63ce45938579084603b444f859e818b0314133827104a615148358097178603dc07c808d01220a6c30787590d6e0da40c640f9812e031412982670a8a41ac07b8f95007202ec5d4830904a6099c07c80f70322066c10a857b1f9e157c0c64309807200a441688310a4620ba07cc54520d603e4046829b0422142c2ce40f980d200e476c88c3164103ce423830903cd03162a2809701e6031206fc93105ce24ca062c0970a8a41ac06280f9108e126463880391786153c60d80f7249a1fc483480bd0fb2007c0138091175238b40de823b01be15dc31890250c1d03e601c851a818b00e407c81df03ca031414d82591c09031602580c481f300e48ef81bb004e064405c80f91f2d12662a28097093203ce14083390a5e03cc0c1864f86aa47f41988fce8c47070c13d80de8a5f0a04147803903ce146e92381ba86730cf419c859e8933153c070854520d600e424c81bd0a1f009c0c88d9e8933153c0708545007203dc8348027011a06ec11d818c86f309ec0e1423ba0d608ec1b288d10613378c391427b8286299a130c71718be070c2e584df06e903b63188e5281bf24e45218a3d148a0aa451d40c5811a111c076918f01bd030e4a18931127e24d4311829f04c209ec3fa850f1282142c45a89450dea0de204bc5d103ea025c06280c318721e1466140c5812e17441108239018a056c658876a818b025c2e88cb1018908266df8d1f1bea36b20ebc143027a345a062c2b503ea15ec659879307de2d0a061c0970a8a17448358221047207d40eb80f704ce3e5406182090352073c06282468413088411c85450ba241ac1338f9501ee07d40eb80391e4a0f046b08ed9032e0a6c78b81cf82fa0932061c221047215142e8906b012e099c7ca80f703ea075c01c80c318e22f0c60780bb1c5a2ea43ec81cf1f4609dc839885f10a61a1432f87691cad073e11082390a8a174483582671f2a07d40eb80391e4a0f040e78028812f17440fa8b6d012d03662bd84a91cf1025e0fa80c30a8a1744835822104720c2428d80d902b601ac04b8cb704110cfe6448df5129d03660fa80d918e2088411c85d1067e14bc3c587f915561d041b3894b1f9d0cfe0fa80d90a8a1744835833f0f161fe4555929f0e820d9c0b68bd0867f07d42e8854520e646ac3278499067e0fba327d06b0ffe38b408f8759196e4554327452f83ea17448d587950a5e0fba3fcc1f50f1621541b38aaa8f2b07d42e891ab093238b4297c097024d146e18481f501b2030c63885450ba241ac11082390af63b6c3b581b70f16056c94f8aab06ce1d047e78cf320150c264bb81f5018615142e8906b044208e401c81d70c72146c07b80bf0a5e078465b8f9520e62ea413b86850cbe0c24648452f8072088411c81b5049a091c010836302fa031228dcf8b03ea15142e8906b12ee18e409782210472075c06191b1204606dc0ee929f1c6239e42068f1715260e5c6c98c7c88973d54093433f812e04aa0e7c1971291030e2a285d120d6088411c81f50ff20cfc27e80c302b600e40e780ab016e067c0d488b304ce30e47ca8fa309ca41cc3db86850cbe11143ac829b088e11920e7c5d103ea2db43fc80c302b600e42a285d120d6088411c81f503ae112c1b1817d03023e5478b8fab039d112e0fa8221047215142e8906b0ff2030c0ad81d700720cfc4bb824d03ba32dc7189073017e09dc3428cf713f509de20e90d6818b3c5c7d540c38ba21e54061820d06a6331c7e787ff1019030e3fc879507de0cfc27e8221047207d42e88bc30a8a031422581a9056a21dc12280c304ee14bc2cc8a85070e0ef4269444b8ff238b4062879507de0cfc27e85450ba241ac1108239178620341b3861b0a364a7c573844b02da3f3c2f884d4901b03143fc879507de0cfc27e8977160615142e8906b044208e40fa8f8b15561df440681e11112219c678480d9f1613d42a285d120d6088411c81f5048a07f46538cb507b60fa42e281c31d8e26b478786850892435a062c7f90f2a0cfc27e8b03018a21dc7d682731142061a3cac5d100720cfc406819f03ea088411c854520d606a461c81d704ce3e5401484fd0f2a0d9c30d901f105d1e562e8833f101a07d40d4824c84ef21e442f40c5867e13d44bb87f9160607d47c585d1101a0fbc062820d06a63f3c3ff8aab01ae329c63982770efb0e64637427794d61e5469d841119d903163fc833f101a0fbc27e8977160615142e8906b044208e40fa8f8b1c5a) (ReplayFast.packedGroup 6 0x34e449684890c1a2a7a130c54f0b9a08ec2a2906b117e1c5c92d894108ae27ca11dc76b04761a1434885450b9a41ac00d8097178609843b78921031a04bc0ad806b1d96062c08a8117079215dc467860f01e60ac4811830b072e2f4c06249218dfe0d943ac81e68187248406142618476173400d80970a8a09844b2817d10d21bfc1aa8f9b0ed1259600d815b00d615140c58117079215dc0db8963856a149a11dc23b0ed700d4755470396022bf41748b1a847717342bd854520de41ac00d809712c606840d188470ede08ec0ad870305161daa381c8b50e0508ee2a2854f031a22fc11d4963803617342a2906b04c2056c4b1896502fa0d541b288cf1f2a149c15a8453158e27cc72449658a8a1734835818b0e2e0ce40b184530ca627cc467829a92c7006c130815b0b9a41bc2a2906b0e0a1c0c15a8f9b07222f0c4678a568e071c5c386817d0ffe04b48e0825911a1098604b85cd0a8a41ac2a7818d030a0d541b288bf04c2252c29384530e0627cc07c494b8e0a30424a0c7130e2e1af4715474d80321d32318c8cf0a8a41ac0358bc30c6218cc5a88f61249118c6467854520d62f0c0db8ac70aee49240968f8f0c62189c4218902927f31c406b8aa119922e5c6c5493b812e38840b2818692731df4638492d9256059412c81249257151483586910d0a3d545fb8adc923b10142008464823701ac2a2856f035a046c1e448b380d600cc5e18545036e18ec2b78f550791227e27084df19c62e5c6d74889824e04ac76c8841164920b619c91c88ef74384093823b158d1bb63ff90ff1c59196e32d860086eb0dd43768b410dea2c52376c6ef0dda1b9c58946d58df21b84591452f98e2317c4f285cb167902ce36a86ed162d02366d68dbf1e9e347a02ec6b11921006e07b808d0b9a006c02e856d0ad61fac40d902480bb02342e6801b088a099c01c80970a5e02ac02e882d01663b640f3877a905b006c29780ab016e02342e6844504ce00cc04b8545026620b47ca922f10f20cc442f4879a45e062c19e885f94e6168a416c1a1088a06b441688190a5620c202ec04b00ba065c0d080b30051214e02f885312ea14ac4fc48538eaa214c4e085151385214e11182e513251d564b182a912c91c1e4db8a0505ca271a297c097011a173400d850384ce0614383818c899f25d43aa8972895324cc4a28947055224d2152cae315c21bac565401b9d5a006a058c18b0a060cf42a8401b812e006c254876f1f3602c40c090a7175200e404b84a90ede06ec012808d036e15bc703801b01620cc42e6856d028e29a4152844317e102c604b84a90ede3e6c04685cd0072006c0dd81b70ade15b40a380251c0e29a426780b103160cf45d48550899f00e40dd8027127512a604b808d0b9a12a42678e2101ee062a28dc48123d50fb63be8f3b07d9133e254801b028e00e47168545012e04cc04685cd006606dc0dd8f9b0ade15b401281911c0e38c40c58369057603a490082a5854a288c05a91a11cb231c2152c09b054a468464842a593ce27b415289a481d3164407483948953006c0a38e2d011a025c0be817b0a36211c2978179095222d422189f28953173401c84cf204606f473c80250cba15442b59025095119762c88bc0899f17342a2856f0ada15440e584cf038622741e4452f803605ec0be808d0b9a025c0288e151d02164c2ca88b50cba14bc73c465d8ada15460e587f88a3705ec0be8147007238b42e681b703763e6c853856f0ada009470381cb038629ec5d487f4858705ec0be80331c2a09842c982c308b22f8200dc0970072006c3b7851a81bf251c495893c8173070c13d80de8037006c2a28097007204cc04685cd0066143c0dd8e210845006e04685cd0072025c2a8876f067a0cd41978173036e06ec2b680270036072c05c8c7108ba1c8a2a8d18f0a8a025c01c8133011a173401982131c5a19740de81bb0ade15b4710855110ea03dc311c42f01791546019918f042617342a786230aa205e444e8e07099e1fd22a8c033202e15440c6465d804e1972109c03900d6023c76c8fda82ef05dc109480d8c9646723fcc7f5038504ce8d381328feb0dbc504459d8b3a31c23cac7cd16d2171c0ba408d9d5a0232062cc7118be035c1eb85c91fa502360628545012e023414083390f2a02bc327818a8fb3271472d89c68f6f0ce4835924905a62fda3cac097011a151419c876f0502031401c81bb004e193c49d80b103151e1622f902c815b1dbc293408d812e0364062854520d602340568267015602bc7ca84d10a17142c3b4c7590cbf124c2cf450b8abe062a268c5790af60f040d640ad812e03642a2803901ee1dac05688b50a16429a056c545012e00e406c876b018a41ac07b808d09a202b43b4865e8ed70a0c0c880f303751da60298f168cbf0a6c70d852792da2874298852713ed14be0288c0117c1134604b80d90a8a03dc04690a71c3603ca0bacd5516c236b2046c09701b203142a2906b011a09c413380b7015e05d413084d113e6119410a84451f9e1adc30a906f0f6d13468ad871f09a21d62130ce811e5105d606c854520d6099c7ca80b7015609c401c806b022e3b640d681750af608543db865f1f9d023604b80d901ee023206cc28b0a5d023604b808d01b2113c4f9850a81b30234062817d028e38b404b854504c205b40b8891d01b2)) (q (ReplayFast.packedGroup 6 0x3a60358bd8819f1fd40e180c38e0e25fc4c782a912f9016e3fa826080373a8c06780c3012e006c15c811b0ad640947888f390fd6381c2b685a50ce6016c710854501d204bc0ad8117023a37f435a8bd3127d03a608d809700b61dbc00d82b9018615ac70380cf0ada40943f5902301d20494710812102460fbc39041238036033c04b805b1c42030c08d856d057215ac81287eb0ede381c81180e9024a15146fe8e5f02462f4c3918c708237016c2a280970036233c3b780f30186033c08d815b0932386a096c7d9025a1bd43718a068237016c04b876f01861e2c08d412d93fe1b7c501411b80b6151404b801b119e1dbc07982b1019e0494710811b07de250c49a8945126224cc37a88d88237016c2a28097119e1dbc07982b10186046c1de85770e9a3e3208dc05b0a8a025c00d88cf0ede03cc15e8283019e0ae46fe8a210b3e24ec10a40c38186025c067805b024a388400d82b90a8a046c0ad812d023a1ffc08c83c90fea15bc13082b1034e01640f34261838607264bf9251131d04b600d811b02b6030c2d28097019e016c092876f1c42211c15c88cf0a8a04cc0e4858122e20f4c130812d0032009c0de82b114fe378c400870508aa062a130c12f022605a40b281d103960ac40cb81a71f2a00a20e8c1c313ca216449f41c98a8a15bc0d08dfd039628843fc411b8186025c067805b024a388400d82b90a9e07243fa87ff02360fbc25441c9838649c40908935128e06841778930823704943b78e21023604a481483bd22e228840d08550824b22d44f984530e0904860e19271125d046e3b788470a8a04cc08d91710256006401381bd056229fc1398e1913e6071c2fb8443240d046e3b78e210ade068470381cb024229ec0e181c9116a1fd2061c5450af20f4c02d80970036233c3b780f305620af415f8283019e388407881cb0ffe0b5c2cf80450c0a17dc10a9271086e014404082d5022a030a078cc7118be070c2e580d1940227fc37589c480b7025c00d82b9019e034408d82b304c2016c0c0817f1cbe0a4419580570c622b1c092405b8036033c08d82b30a8a03c40ad817b03a216048b88f6107a604b43ff805b0fea193c4c342b3856a115c22f8f9b0721074600d80f102b601ac068856f1c0e04742a28dfd012e04cc08d80cf025e16942a781d1221a3ce41f6870709a214ac0eb82a58dee1ba44e441d7936626fc17289ee83a33e6c2a888b30b22184a078c01b019e03c48b881b71ec20ad485583ef024e04ac0b487ff0fea49c415240f18036033c06881d107de062449a8947127a03c437881c283a30624068856f00d6381c2a280970266046c06788cf02ce048c0908a7b03a20acc7ca81ac83a3025c00d80cf02363e6c3c281d68237034400d8309023615b47f5411b8612025c00d80cf01a216942a282bb025e056c0be806b0d6a07442b7811b1c0e37f415a861b0c56047479c83ed259e193c44f8c8b09ba32221f6c9e507d907468b881b71ec225a4096411b812e006c06780d106120aec0be86b502b601ac2a2856f0266381c6fe811d090e185c2eb811b146e014c0e8885e8baf033c04b865f0a8a04cc00d815b01a2233c5e188b3259e3abc32784cf0bae227c2968b8c8c9f01748d0808c85770c240c280970036033c068832f06d20abc15d81b71f360c3c2b78e07024603a40ebc63102d20594327865f24e2075c9678f1f113d197e0e189e50169193e49e893312620b9c4f2463187de42aa184c18d0612062a295c12f00ba02342958ada89a31d544ba43ed87da31c2184c0cf01a2006c0ad806b04c2151408a811702d20f242b781b7056a0a943ba8706860325fc375898e854b070c4f282a4857301ac5c842618ada15ac5a781b681e320542a282e5126624bc091856f07910346067809704c203440c0817f0572193c72f40d184c2006c2a2906b119e2f0c068815b00d603c480884d081e315142bc83bd04c2006c068817b02b603c408182d3025a258c56342d397ee19ac1698759166103460c48261119e151406881030d09098604b801b019e0984184815b02fa0c0417e8630860325542a285790af60ef432f8301055e193a32fcac71f3604b45fb866b0656197a184c261061217b4293430984c2025c00d80cf0a8a15e41de86910612049c0948969158d1a4619c83690576149a342d06b0672183614d894b08aa27ca130c0970036033c2a2906b178606340ad82610932233c306806b0c661fac5a88f550cca3d84096460d803606340ad8261119e01ac2a2906b178613460db85771c0e3d5431385268933151419c816902ca402c1c6c7591082167a130c01b12c60982185c38d093109862a2857907a6006c0c6815b012e033c0c5823b825e04540b481cb18e227943e683ec819f033c080823a819f08ec2e680970a8a033c71382bd0ede0a2c07940cf812e006c2e6823b0a8a41ac130817f06aa0d9435a88cf1f2a033c37f8740819f17341aa817f03021514837830b09a2033c02b430b8af61514467877b06130fbc18442618036173411d854520d62f0c130815b02f601ac467830b0d2240447aa81b70aee0f22185c5cd20de1c5c38982b50d7a1adc5638cae84c3006c2e6823b1786151413086911f5a06dc2bb818906720c2c467892b211a2e44542430b8a8a1734342823b00361a447d681b717ee15dc8358bc3082e) (ReplayFast.packedGroup 6 0x42ca05cc01b013a15942e680b90c8a191c3fa8b8e8173006c04e85650ace15a42e680330a9e02e401180911c0e435c337866900b61114067405b8032200c02d40b99786006c27e809d0ace00cc07485650ad2173404b80af088a02e4130892f0ffe1fd413d40b98aca17340e1889d0aca17340e187f504ce00cc7d18f95067a108a057c039018245a483487051c4e06d40108ef4813b006c27e809717861514835809d01f202bc19680b9119e056c43b812302fa006435a811f249105fe22484d4823b2b6c10440b9812e02740578545030203e400d80392576048c05c82fd056206d4012811a8173027407c8545012e02bc01c92bb02460464196906b003640341e08c1f013a03e42a280b9028e1bb408ac98f12f60ba44be40b9813a03e42a28097015e00e495d8123023204bc00d84fd09fe2f0c08a857102fa02e208cc0ab0031045607c900d0782025c01c92bb013a02bc2a2832d20d6006c76c817d0d6a307c00d84ff1272025c2a280af01f200e495d809d065a0604097906b017e08547e782770d820312057c0f9013a1514835801b09fa13fc5e1854f015e233c15c815b1eaa201408e8115056a06a40bf81190c5a146c33886b70e0e1344180852a82ff025c00d8115015e0ae47d184fd04e60a0c93a82b502fd076e10486b115b505fe028854506161aba08ac11d0036025c05782b91786151483588cf09fa02740ad8f55100a03e4564811502321ad43db811e824f1ac4104411f8ffe1d0208ecbc3003613f42a2906b012e02bc467809d02b60ae47aa880501f2048438986b7023e18b408e411f846626e208ec54520d61c4c35b8f6721ad02be07c809d012e00e495d811d04ce02bc055811f1036025c07c92bb0a8a41ac5e1801b09fa15c40748fa31db2201454480531f2a297419c8906823f02ac05782670a8a41ac00d900d07823e8c7ca83390315047607c809700724aec2a2906b003613f45e1811d0ae203a43768bd30036047407c809700724aec04e84ff1272206c5e1801b09fa15142b8812f012e2a24062411d81f202742a2811d1592051c376411d81f2025c04e801b09fe24e4090812f012e3b14062411b8072151483584fd178615c44028a89204a2c2c13b80be81f30274097854520d6006c27e84ff012e2f0c2a7819d035e06c42ba8573117e03a40ad86ed01f205f419686b50172045c7038a8502360cb483580291db2014c10a88d1166d045e412882305d220ca05cc939022e0f1405c411b803e2c2c3348768822f24e443d80c481f315145e1801b09fa41ac2a788bf0aea03a43768573035e072c2a28bc3003613f42a784ff117e15d404e81a5025e025c62f8939160e02e654280c4813b1514835801b09fa025c05c8117119e0ae407c887702460cb400c809d0ae209542f6880510aa40940da8ed90dfe435c010859f08021014249817f08c9027605c8117003613f407c88770a8a025c4678123003241ac5e1809d125e0bcc4bd409d90ee31c462f892f07de041422585c902d205fc4d38a0112e2249c06b89eb03b6136c04e40198032472a07cc1170572233c2a2906b003613f45e1811b04e603e42b88805151203a45f58a5c81f3045c00d811b24ea06cc04b82b9119e02e48d5811d125e060c1f780f9023e222208ec0970172049a08dc097022e0ae446780b90a8a41ac00d84fd09fe2f0c2a7811b023a15c440280e914d104760e48c7118be24e409086d1125e17244e289a71402274430f829f04661254127411b812e045c46780b90a8a41ac00d84fd1786046c2b880e907de24ba08dcaab0a9e0484368811a822f02e42a2801b012e00e495d8117023a08a437682b184ce1514196825f20d631d47ca82b10abe0e3428542b18a8a0cb4835900d23560f0413385451f2a0da47d18091115e435a114c01b023a02e404b80392576045c11487b5024f049c130c92f12fa0b8c4bf4229803602e404b80392576045c2a286ed024e1484499893505ca251a093cc7118be17244c5411d8172025c01c92bb0a8a047409192470369048e3b782b701e5047600d80b9012e00e495d81170a8a41ac27f811d0ae21bb455589390246435c43e9024824702440609169080220a4402411d8172025c08e81c9024331c462f81c30b96262a08ec0970172006c01c92bb022e15142a786d10dda046e555811a822f151483584fd17863d5471e8a9481f301a42a2906b09fa2f0c7aa8165207e201487081270ffe0b4c00c802701f20ad40d48877008a1c3c02f9273143e28d41148a2e81f306d415f82b7008a1c3c9398917038502e62a2906b003613f427f80971786153c0ce81af036215d42b988bf01d21bb405c83ef0572381c07c8ed900520144357893112660e2c1738939126d03e62a2906b081222c404c90d713e60a14148866918ea03e205cc01b09fa06c40d781a5023a22ac30d80b9004620644189169109d02e608e801b09fa22ac30d8097035e15cc5e1854520d615d42a784ff117e03a43768e07150a2cdc30b81fd022e02e428c819b23421e5459e8aff05d22c2208ec545003641ac2ba854f117e15cc0d7811d06aa0d9407b80bd0fe2381c7ca827717522ed208ec54f012e006c0d78573178613f42a2906b0aea22fc07486ed0da2072c08dcc7118be17244e289b5134e196c500411798e2317c0e189e50b9614bc59d86d3167d))) (q (q (ReplayFast.packedGroup 6 0x24e00d81f900b21a7c2b88699013a15ac049900b182e02b2095cc7d1916322456a8c4081f303e453786f7149903e637c8a4e81e7298452f86f51495027e37a8523161d02762228875036d024e00d80590d3e15142b5906b0d1a2f0c04f88cf0c1e15c41de81f90126034c0db8f611ca20c3422083912432102a049c01b00b21a7c2a2856b20d61a345e1809d013e233c30787590d3215c41e98b531092389c0c6812f012611044038465072e103409680f28127259c02e8093023903ce8d08d931b59027e2a280590ad6167c3ac906b00361a642b8809d07a60884696820d0472138c51c829b013e496a05bc0b7008e253c68b40b7824a138424b81311299027e097812d192204748d0809393d6148c4f64059813a0f4c1e0801b03f20b7c5e18545012600cc2e685d10ace02dc1368263088a016417c8303026603cc2ca8591066218dc07c88011f2a181432b8197034e10dc7d2802911620414155809f193204ac491898d055a263a095c141128d027e1558997127a27bc4ec89b3124a0c9404f814481e7151404985d1003602dc02c82f90606173422282630ace00cc04e83bd03f2034c7b0812b01e6071e092892e81e702d428f898e80b3024c2e680b70036098c13685670ba200cc04e81f9178603cc32385950b2209e418b80f9034e1dbc0f3880100b2052445841278602263207cc6471ca238d41ca844708820a6c361860e81e7006c0fc80930ba2173405b84450a8a00cc13180d30ace3944406809d07a603cc07c8316824b09d40238cf481f306240c6925b066a1832079c12f0fea076c64891a1197102de04985670ba21734019809d07a6006c0fc9023036e2034423876f024a02dc15b8de3147203cc8d08b8c81e7279c4f6851113d1034e3b7884703ce378c0e385a2816f006c0fc80930b9a17442b381b7024a02740fc831b062609e40db81490ede0b7432b82c50a9e11ec05b89bf134a18044f740b7a342355468f901d1b89025607c84dd09c235ca049c3bd0782006c0fc854520d615ec27e80f304a6098c0d4819f0366024c17c832d1f2a00a406980950c3602da07ccd7b09be35c2069c54520d61d643388a790535024e00d81f90af603cc0d9819f04c6094c27a854520d602741e983bd0782049c04980958d6e1af486b8f95005202542038b988127151400d81f9077a0f4c04e857b09ea03cc13181a9033e06cc049812704a62f0c13c8445062e04bc0a484f520d6034c19d88c500be0dd407c8aef03a103e607c8c6281a70f047ca86cb0052181445889810132034c2324127a0d61d642cf871304a61114022817f025e09d418b83330536438462e4093803607e42bd80f30366067c0d4826304a613d42a2906b013a0f4c1e08c3924fe3e5451c8fab0052037404988010b320c1c222804501fb04741af8275092e37d467a40f3803607e42bd84f50a8a02741e980fd119e049c091876f01e60c6c18982bf025e05fc38b827882ff1c3c1304127803607e42bd84fd024e0d641b08867016d030e0bf80c2824f006c0fc80190af613f41de8bc30626049c13382330e261c5c4668e3e84cf0f4c093801b013a07e41898279072e0c6c2bd84f5025e047411480b31599049e00d81f90636052418981271bc21c4a093c01b013a0f4c0934261808a076a093c1f9062609e418d857b09ea049c097811d161a02cc4e84127824e08a405989c50de22802059c6f901661b52114c9bf13d61b8c4f841d1867e359207ec0fd03ba078400d81f90af606640d582210472151483583c106ba06442cf8fab0c16034c0c5419186ba0c4c19b866b022905fe08f8a030dae280208fc6f30dc2281a08cc9eb13da14c44b5411586ba2d9a07ed243003503e626f92a6818b3e54516409d8036054c04e40c3978a27ba05bc98d12ba14c44c5409d80360f041de809d04d607e4061831906360cac05b85d10ace2a5c5f382dd108e0adc0c88b30816f02dc061c01b04d607e42b88b4a816f1514835801b04d607e48c9831b016e048c05c40b7803607e4135831b06320cac31c409d84d600e4047814d218638f476c91692322463c4288ea8812f16549508e6c80373a8c00d405b89fa2f0c2a28a85078a05fc86b401b803613f404b8bc30a8a0274019856700b604cc074815b016d0306034805115ee34e205bc05b07de006c04e8569125d016e04e85cd012e016c33e8097013a173402d8e21003618a42b285670ad200cc27e8bc30a8a03a406081190302030c13380b706d247f419885a3103629cc7d140c3807206d405f802504ee381c337854d0cd2045432f40c195d624ba05cc019015d016e04b85450266006c04e80b9025e15a402d82670156206c04b809d00661734222801b178613f42b380e90aca15a42a78e071f4629a47ca80cf0d861b142c890d7080a0e3c1cb80c30189016e00d809d0ace00cc2b285690b9a030401180911c0e435c334805a818302e45e1801b09fa02742b3803301d215942b480c10392006c04e80390aca15a42e681c301f2009442281b5100620c207cc0970036027401c85650ace15a42e6803309fa2f0c2a78e0701f200840da876f100629a406785f11cd903e600d809d0ace381c05c8097025e15942b485cd09fa13fc5e1854f14d203e44338ba901f903e601985a5019e17c40e840c1807201a4028808115f600a46ef817b0586) (ReplayFast.packedGroup 6 0x27c71080b906d20a2405740b9978609fc1578e7f10e23f2204fc09f003502d604984fd003623f45e185450a9e02d40fa81a5035e15cc2b488bf02661bb473f8fc9022e2c1c62f40b5812602d400d8293178613f41448e7f1f92009400b8281013e1ee43b78f72816b02d405bc545052e469c835880b0ba2085205ac01b0a9e22fc27e8bc3015f39fc40d8fc8813f13f41ea8bc30a8a088484882390d163d4c73f90d7012f22040118f668127006c47e83d517861a8c5db809306a20d6405a815700b24814347845b05320942049c01b176e055c35181f909fa23f41ea8bc3211e024c14982cf1cfe457486b409382ae1a8c1ea8b7d096239fc14c91a710a2116c031c1790315006e751801a80b7012c40687051bd6018a02bc0ef00ae436c6f5402181a2008437786f5140900864e386e71391006e02d8021003607e45e185450126025c2be858100661a7c346809f0266183a04fc44908fe13541e484d3003a197204bc01b03f2024c02d80210a8a233c05b80970266027c59480ae812f2f0c04b40b78a8a0a1c066809f88fe23e204bc4fd0a8a206c54240938036024c467802111ee0ef404b8b29013e02be7ca844309aa1974269409f83f22d4c1318e1b2046197447140978036024c55e805b119e008447b83d3077a12dc0fc8bc30af61a7c346809d0c1e11244f984d517e205b414d8b5304c60d647138b2d013e263404b852300be1724104409f813e27ac4ff86f71389027e04f86f90de6271a04fc09f13d9024e00d805b119e008447b83bd01261b1436090d7089227cc26a816d05360d6400d802100b6233c04986c511ee1b0486b844913e60ef426a816d0536098c823857103f23ff204bc927134e03244f040938ace0ef42a28759098a167c7eb884080b7006c01085450ba241ac11082391786024c5418f252122435c27e805b089211fc542833909a6008c00e840b07fe0d740b6929f24fd024e00d8021044208e41de85450ba241ac0fc8bc3012615ec696869f0d1a183c22489f309aa2fc475a40938a8a174483581f9178613f42b8809311f631ec168862c81270ef483580930eb21314269833906ae456a049c35d0d8a1b040c882dd0c1e06a418b8449039e135202cc70510a20312010c0930042006c0fc80592012151446780970b021a341828637015e06da04bc01b0126233c01081f900b240245e1854509fa186c04b868d04aa1594182863720d60cb409181b50eb2166c3078741004a08fc69c84011fe6119205ad1a706b231d2057c2b701a5025e049801b03f20164804802109fa186c27f84f5119e025c2a2835106b203a40578a2101a602e405680df016e02d205cc26b017102be011882b102a02dc13580ae81d3008400d835906a2024c0fc8059201213f430d84ff09ea233c2a2812f02a6076c0998a3901f2288407480b481f31d14419409380420d7400d402180b2008404b801b03f240242a2809301f2160434f868d013a0464244840513e624747138a97036e0c340e341198a8a07e42c090090792005c01287cf037a0494186881481f3008400d81f900b2402404b809309ea13fc08c80f90d1a122420480ad04d6054c05740f9803607e402c8021012e024c80484ff00ba13d407c80fc8233006c0fc80590a8a033640d83c8812f006c0fc8bc30a8a01ac7038133090a121c4678f5521ae2fea049c021003607e402c90090a8a024c2be85810d3e1a3404e80971c0e122420289f3123a389c72883950b22398c1b78bd70dee281a04bc017004a1aac0dc876f2015024e010801b03f20164804854509ea13fc04980970d1a09542b292bb20d6070486b8e070812240c76c80cd00a220b47d1915905ba0c4408c8e3102350466097822901d332ac09540cd8aca07e42a280cd09c60a048ac8740819b04b480585990ede231404a8118812f016400d81f9201240340668e07012613f4074809708f611144338313050219bc16e40e983f203a4093886708be2d6a074c9d5139e1bc44de40938042006c0fc805920120e5c42880e90d1a09542b292bb21ae0704703840508020e5c04990f308c503e61358153063503a602c801b03f2402480680cd1c0e00cc1cb885101d103ce0288bbd17c103a61cb84fd03f203a486b84050802118c88c809281d319a433787f5088a0c4a066c017004a160c44e40ad80ba03f2010cbc30a8a174483582210472016479284fd01d2424400d8a8303f2402401080ad025e03342cf820d05ba03cc188826b024903ce2a285d103f240247929091025e03342cf820d178641ac110823909fa03a454190d70fe6381c20489671b2a02da066c1f9201609e441e8c38815b15142e8906b044208e402c8f2509ea006c54190d703f240247c580ad00ba047404880f715c902b601085d1003603340a980ac819b03e407940ad844208e42a285d120d60164792801b1506435c01087f31c0e1004202840903f2402448190911f16024c09584f51f1632ac2e887f312ce402c61c8ddf071623aa049c39708c100865e185450ba241ac110823900b23c9427e80e92122095427a801b1506435c0fc900917923e2c22284e310060b0445081b50882061c3ee8021072204bc5d48397023a04ac27a8cab0b8a2cd450b8a8715fe03345994059803607e42a280590d1a15c42b5869901260c1431b81b70eb2167c15b823503cd)) (q (ReplayFast.packedGroup 6 0x1f340908a00812b005c0fa876f0d9a153c0578094816f025c05680d10a4e07d400b854f015e0254059c6cd0d8e0a042fb8866812b111404a80b2815f02bc39440b3888a070c0e5805d0152117c0c5818d04760b5204ac229016602dc04a40d1812e07d400b8219015a15d42b184f9035e034407880210036072c02f875102f20a3c28685f482f32fe41e440d1812e06bc27e84ff09ea07d4056801710ce0b0414282810d9a04c410980d102eb017408ed273023904c61608b5a81a303440c5823b031904864e282ef134d025e0ba857b015a048404b81a90391025e2bd80ad02ea048427e801702f2008404b8fbd026105e60ba801700be0864462413190ce04c4141870a82eb15ec27e84f909fe02b400b907321b209340f08875035203741488175008a393412441758af613d48d580170386017456482ed066a0474770814102ea372c1028ce082833e1c66d8db71b6629ac6a641338f2e36da07ec39508a60e4a056c1f9235602b407e81f90af613fc428880d00960e5c32382970526005c09980c9043a05e409841338c8e19148d7835d008a2efc5ff8f4f183102b60fc91ab015a03f61ea8157096102b60fc857b09fa13e400b80fd078e3ddc056821902660d641a88f95028205e2099c0ad0265050647887771bbd02b607e854903f215ec27e8f77078e13e427f8017235e0d7486c80ad01ba045493f81b304c61f4c10f8f95072a101c76c40fd802e07e42bd80fd02820d4410c83591f2a42ec2bf83c109fa13e48d58179033223c40d58ddf072a0e4c20384550c1e19c417d82d1019a06120bcc017217607e42bd84fd0c36051646280c300bd050607e813383f215ec27e84f909fe005c099828f05021434433821902822eac3b7414189ea04c479890150626239409781b31e2600840ed413383f215ec27e84f909fe13d400b86cd043204c4478887503520c6c0978153175605fa098c8c500be025411440fd83f215ec27e84ff235e0d7486c80fd015b0d742bd84f50502219c0988245035206441898045059a02b2098c28105220d741998e4d062e01140a480ac81fb07e42bf83c10af613f427c84ff09ea46ac00b80dd01fa49fa06ec19903c223c494f81ab01ba200207ec6cd043e1f4c14180550726219c4008397008a110407e8d790c1d047e098811f13fe1b74501413193e227b436d89ea825747cc3764127a2222bca092c5db0d7103b632380ec82474af4210411b8c9618d2072c28b01c904660358a48822f0abc2af40f987ae12e2077c3d51ea503a629d870881cb0a5419440df852e0a4c10a85a081b308944ca40d5856a034e59792ad0df21b844e540d187de056c43540cd9e1205e2048c091083a3e8c05f40c9850e0a5c0f340c18bea258205bc9e5068a02dc58d82790dae2c7205ccac720d102de1a28702816b191c334860f080a100423340af88b23ce2054c9d51346275c4de86590db2180204bc4450c362b22049c02f20e9005e7518016804b0e9c4dc401b904e20cc1778822802f153c45f80af0036024c43f80a9003a2034012801700462f0c2a2809722ae190428d843f09fa2a3c3f48d9d06d102be00d809307aa2a3405480b50036024c43f80af012e0074406802311fa2f0c2a2843f0a360b5474f40b58036024c43f81f9103502be13f828b006608e40f38b06812f006c049887f003a20340118bc30d3a025a054c01b012621fc00e880d00460f545e182211e4a424411c84fd012f1a2c21f409380360f542a2809315be2a3c79280a9012e09fc1448368813f0cb43a040978036151405783d51786027c34e868b1ea639fc04b860e813f006c049890b07aa3c942a28adf151e02a4710809f11fa02bc5e185791b3646d40c0817d016a17dc21382db0c6e02dc8fe85a310860ad406080c908a612ec06b92cf0172327a064c59d259e02e402e89a305d226ba060c959135224a44ad89dc81731b5c4d582e9137502d673f8877061e3f22054c01b07aa024c79280a90ede0a24148809f11fa151456f80af151e2f0c2a7890b016a17ec2fb869d084e0b6c6cd91b5095602641e280b9056a06b443c817b019203041c4838b019a0cec06881d70e0e0a9442940d18386279444340cd8fea12ec64f40c9927201740eb82a50e0d02e6049801b07aa3c9447e854515be02a4144876f016a1a746cd85f705b6109c3088a8f0a9e18ec05c82b3067a062a054c093013e006c1ea8f25151e151456f88fd0a9e02a4129827f051600cc07080d90bfa079c2bc8c71169203242528948819323f4716854f1f9220c4412882710460aa41708833038615b4805812c818326bc4de89d50552274a054c093013e006c1ea8f25151e23f42a280a90342211c0d18195107603042cb817901a601640c5900b1cda4772054c01b0126027c47e854515be38b405783d5151e153c05a86110bee1a7421386cb1b3612ac05b8f95078a02e40d684d7015203540c540b9839627944b589a513e226fc4f782a10f1102de32882690c7502d62a28adf015e2f0c73f8fc9002e00943dc81bb04e63eb4454818a813f006c2a280af07aa2f0c2be85810066206c7a94093803623f42458bc30a8a153c27e8093016a02bc04f81f5034a06bc2b98569117e1bb473f8fc901ca045c4178819104620cc63882a10c3e172c12740af852602da04fc01b12be02d404984fd1786) (ReplayFast.packedGroup 6 0x234205bc69b051902b68098d731b8202b405b8da709ee1f2c29a8cdc816f37046b980b719ba0f8424d40b7a13e322a058c02f24fa01ba056c0ad1b8602c46e040b38d5a2d5c75340b18ce635cc2de8c0519160a7466e853b1c7607fc8f288c8815b370c0568d731b8216f46e280b11b76370406b867b140102c61b08c8b180602be1d089b8815b37046dd8d730b7a369c27b87cb19ba322c25e853b03b2388c7338d18815307d4531409da05e025e73b80958f5244fa048cd870d8e19a41e4408da1f23a52032d1c3001d018e1d890cc80bb29d43f140458ece433c5e3901680472ad4105820706ae3ca2010c4f50efd006e708908880333a8c022801900421a8c00d8155107603dc281401b803200843518045002e086443980230ae6017402f8c9103861724032801b03421dbc3c58b2e80bb005c43980970d460f54096884909c61114563828505020b045a6806280471a8c011805f118a262c4bc8e21044e25fa011c69d0d46008c04e812d10d238840db40238d46025404b812d109211144628bd318bd00860228019004607e42b98017043221cc0108065025a189c42484450d52006c33280d318bd008e0118045002e086400c8021002e21cc04b812d1092138c22288c50502024462f878b17a5008e02280170032008c0fc8573043221cc010805d00cb17b4710852680bb04b431388490d52006c33280d518bd008e02280170432006443980231e7202bc352811f00be23140648f1c8047011400b801910e6008c27a805d023e008610c805f0042324202ec6270139008e10c8873004601742f6811f00c9008e10c8209004626644e68c8e80bb086402e80658042017a02ec21910e604b43e688491332468446288e700ca00bc5f9915080af0524094404583ea006400b805d07aa1a2c351869d011a015c04e857d0a8e02a41b183531d4a02cc5c788f11f2a0112054c1f507aa15f42a3869d0d461a2c00b90d901522e3c4788f7511021104022801f2001015e00c825500ba023434581f5002e02b42f68057171e435c27c88811ea211040c08464815b006402e80950d4602340e181f5015a06a45e940ad83ea093202bc35303c6015c9408246815309140db8f6125122b3c3c940958d461a2c71780950f15017678f80b1011a07d400c80a900ba3a9464881f5002e02b44c540b3836e296c31982fe80bb07d412a88a70bfe017402bc35306c6015a054c1f501510176648805d038613d4453811d0cca198c943827b028102c604681f506ba02a686c805d002e324405680a9194902b62d88ca4815313a43d38c99190e360464f40978bda047a046c019011a17b400b8873023d02360fa8017003221cc046812c812303dc3ee408d90924a4c27140658762105482b8dcc808b20348b28394804332940108201133100862db8ca480371d4400d877901b1006e4e282231331006600d83d5015a005c00c84ff0e523ce4057841f086215ec2bc83971eee07d46c3867d008a017c5d38c1318420f6c7964019815a00640108955002e42ec00d808d00ca3a8c71080c300be149c1ea914d0386005c85d84f509f213f40d78f2f0a2e025c5348e7f012217246094097895612c4206844d025e025a032c955002e452c1ea857b235615fc27c8f2f0a9212ac08d8395009638840a2402180360f540fa857f0a9200648d5857b09f213d41a9836320e6005c010839700ca12c4255812f11023e1c5ff4065802e07d400c857b09fa186c85d80c2804321447ca80dd07261f4c1234019804202b400c801b1d46070c00b805d00ca02a40d781a10a4d02a61ea80170a9e072c7de80a9229a29a471691dd016212c2032c3d50a9e15ec266857f016e033a010c0170166111405680190386006c1ea854f00ca017405f81cb015215e48f984590786294200cc021002e02cc00c801b015a019422283d5017e15e42a480c103960b5c19a91f30ede2b1c82440c193ca08a205fc3d509fa219c8a68130816f152416b91f3012b0a4c5ac401980360f540fa857f0a9215ec27e84f9002e13348d59073015a006402281c31b36453425591f311022b2414382728033191422288751ede00643174091936a280417489a680af078c02b8ee6804716bc2e38d7680373a8c00b80ad0036023404881f51c42149c33e80ad0036005c85d808d012207d471081af03622554797809509fe145c27a817501ee49341bc85630aea0674011801f071202fc8b4840d012f05f425d81328047070c4aa80171e5e13f427c8e2121760e54220860f012e008c1e4866f0181025e27280290c8219c204ac5f5099d024600b80ad003602340488b8f2176047a048c57b09f2006c056801701223884839835301b9024600b80ad0036023485d809112aa452c0a2409180360d8c1a98f9520e615ec27e84f92356005c85d80ad012a06cc0cf887704be2c140488f771a7d025600d836306a63e54839857b09f213fc27a8017015a023485d8019048e1f4c4008393088e0e5c8138039023e0472046c4450c3617e427e857b03ea01944aa8e210a1a3e6c07e401b815a005c00d86450c8e01145d38c19182630740e18c2107b6050c26d85b122ce2e54017840d1e722ffa00dcea3003501960328875074e17e447890ea8037025c0fa80ad016e06843b78847012a03c4010801b03962fe416b8e2d0cda084c7b6805d011a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c01b802501860f5c067849b19b5030e0948042815b1f1c05640bf80a2016e8408ba9019100d69118131004a030c03e800b006e016c2e183d702ae00d49158f1303b202fc3b187611cee1d6c3998a1b00e233bc7458ca8817f04041d38349009608c4116834111ce0e4445184410239016e09880c3004a01f4005803707ae478c94e847d02ae4384452805b1faa126c654405b806a170c3978e770eca1ea41f4839700b6239c05f822c80b700d406f91d300b504c606181298b86240208fd0b90e4e23fa03ec025175e01f208ec8830e3e0a244c8833881e3052c441407d804a47146e4800b0f96337c017807d1aa6057c1ef806f20721c9c38d87331d161ff203ecc8d006a30346048f1303be052c23e90e123a623440b38882801700dc01280f1001636c403e8da8801703c401b800b152245246de40fb800237fa005c00b004a01f626d8ac4801700943e580f119be0f7c017806f03fe1cbc39387650e361ccc945807b00fa354c646800b02ba00d40f582c514823c4c68d81d91bea3d3c29285e281e303c4449804281e303c40218025006e0f5c08e92230936334a078c043112600940218037023a31fa071c11f1109010e02180c3806e00948e29223015e3342021c037004a010c06140a189ee37d2021c7cb18f900de8098129008602846048025213e0f5c0718dd319ca172401b83eb0f521e9c73b875b0e6614ca01bc5c9213e339401b8f1303b204c40658dd10e9e04bc07d8d06819704041d0804b0722228c07888db08820d943299065019626e2098c0371e26076484f8ce515a2348c016806f025b1cbc3b285e281b3012c1c888a308820362071c5c908de136c1eb83eb21aa1ea43d38e770f4243ec63b810101c62b4469540e386c22c4450b832101c60a9c2658e430f0e0c8a094c129158a010a094c0430142009426d8c948243001c558411f8fde130c7e2411d8b860f5c26d846f2136046e32687a901fb001c77740a19e7e0282078c101075a0d240258e9111460e4402c844106aa1af406c89b9122607ec3308af10672130454040a180860284012803d0b860f5c16c91a11932417c86a87a9189639dc56890fb0385028601280430b8603c401e82d90b860db44f584db185e028404d80f7085a249c4ed83fb0f661d1c07140a1807a0b641cf85c313d6136c5bc80fd023602841c0837f09ea13ec280841b16f63abc0938c6d1452325a050c03d05b20e7c2e189eb09b62de407e811b0b8627446218c731faa049c3978943117a1f1c0568c970e0a02841bd89f50a5a14a44b888b513fd02864c588bb13b613d40d7855b134e04840508181124d046e1cf8361029241140c48beb24b6059c08d805906fe117479a411ba4ca0ef41df91910d0a3e548168f3481fb310c7c18c5481e300f416c839f234e014487a8be101620ef4078811d085a22ec44a8e1481e32f8485780f101f902c6034839f007a0e041bf8501016103f622390f5234e03f45e781d311a2046c32988b5056a0844445411b8e2e291c38a40fd82b60fbc48c40f1a15e111c2208be121ea0d84078809902ca2f3c91e805702061eaa078d0af08822f8487a8051234e01a476c923101b21432067c15706c203247b29080819703b438a4043819e372401280f1007a010c16c8dbc808716cc6e38c8d00960e8407e909f19be0f7c46d850707421c140258391023611bc01e8c0b180e30246068ed30e5e1c9c39687650e361ccc3ae8f13088e11040ec91d311a20c744dc80d90ce631c40ff8719094208ac03e800b0086032c209840f068609f208ec39f1f6a10b407b8705077e11ac7328653018903c606780f1202636f2078c0cf01e1046e0a1813f027231dc68d91e31aa503c6646804b074203c407ec85d1a3503c684f8cdf007a3b4c3978f130eca07642f140cf8b7a033a06ec46f0a7620fc006927a8163469c87a80b0819f404c0128f3f019e240206cc8dd1371033e6488c89019e030a06ac3dd0c7a1922067cad1188204fc7698de515a231041cf8361215e033c71d40d3a15e188422088dc81a3050c70481be81931a6c507405782ce0b3402b40b180a242bc5f08ba908a213ac0588a54818730b4057c3df093501262098724804b00940248d83015e289492a8d68815f0094024805f18ce360c01b8239015e0b646bd40afa13e330401b85bb1e26079405783b71b0902be1d0804b17be228c1c8805908820d5429d80af11a6237406b40498092326c064804901860092064c0c90092326a064c025009203240608c30819300f401285c3009203441cf90f515ae07ec56890af0882469c64f80c906c226e431088dc81a30e5c7428c9f192642bc29d88d301ae2b441b08c45005a04fc46480cf9d2e19cc27a8717089e22ea064cc9d188a00b483f4049809200940678db50b920322067c049004a00d41d386551126030466a4049806e0094067909f0b92339c78981d903fe08b402481d4819f170c0608e91075a427c6758ce3009614ec46980d715a20d84656802d027e230446484f50ce639d45d4871681931f2c1cc802f2286339a061c893190103061ed849a817f076478940b584062e8a058d0250e1a199c05a83c8815b16b429c820307c214d412e85150b1100966e280ad1b4e1f2c66e8dc109ee35cc2de8c051806190c29a80b1072e370c3398c8b009600943828391088e) (ReplayFast.packedGroup 6 0x30ca025c1230b7603640a185a5193617146518367073e26e43398237005a332c62340438152012c6148c330086049608e8c308097012c08ec11d0249012e1ed848b031a332c0bc8c4f01ae2bac025417987b6063466580d9008605e206cc3db1936036462c418d831a035c25a8c3c831b203c0c0cc47096a326a091cca100863272054c3e3002e30d40c0812307c6005c2d285c5194a1a64054412387c6005c0bf83db07c6005c5c584db21aa048c6244181830216941f180171716266a0c0c3e3002e31e40a1817502ff049464e417981ae326c09d8c5681e308e40784145a5124a5a078c145073e03c4568872902f2136c64d83b7186105e61ec817f030243542d5817883030edc623417f87b244cc611417b87d61ea473b88cb03e2459a0a2c585024903c60a283d90b0a05ec2d580f1187a435426d812501ad05ee78f81798b0a311c2d88ed31cee1ea484d8125193505d65ca840d1e7105160a2848b199603c45758c4f08e2059c26d8ccd01ad059e2d583d917fa001c8b3414599960f647ce8c3318b203646668c9a81b3057c06c4133a02e433c03487d309de04ca0a0c42d063e040c132409980a201a485783950fa613c4277860917c60f2404c8377005104ce5f18f6c82630e7c01d842d112a0e0a094c895072904961cf88e908863bcc428801500aa3cbc28683810c060ef443d84d302e61b2492e8ff311ad04861eb84db09910476022839f10a1045602b86890d2a13ec7668f551d5e11048634057873e00f4696838100b20ef402b406383e647d2029c4e10cea018c46a4045873e1c142218ef317e2141c7f98ad32181008e0118239022a011461583db18de050c08e8c8501e2320c79d85b103ea2dcc11e90052136321c1cb8c810bb603dc22185431c4a0494234805500a6435c329829b1db6384a08ecc6f07c6005c641804302762a6a022d0cf0d6a0114628815d176504560118115023a30fc6158ed31cee1ea4393873307b216c4802909b072e3204712803f11e504761f18c3f18de3214615802d002e0f6c641813b1566010c2a58c50822b008c086cc3f005a0112011c023021a07cc1f191af06ba19cc47282c50e7a30ac62883db0272045464180170f7632146438541144e08f208ac53b1be616ec00288c8821b07cc8d7835d219e23943329101202d008e11c8023021a045408881f3023a344429d85ab082e20745568d0e823b3b4c73b87a90b62401484d8417254d04560f98115023a3aec689411da34e243c6a58abb0d6904560118c3f09160d7c7698727005a32146158c8318a20f6c29d88d508e23b0483c87d111c2321a086c23900460434867811198560edc641410d822a433c11c8023187e321408683db07ae28fc66a410d9da639dc3d4802d190623542dd909b0a95008e011810d0292044408ac13f187d044661f8ed31cee1ea411e87270a820f6464385db0d3216c486a8861091a29c2011c10d0a820f640118c3f1da61cbc393871b18a211c43b9801303da0814615402386ba07cc03491a700460c7c14082631a5a159c2b2855d257e458408a410d87c6005c64240a387ae028a083c0c900dd04062f580170bd1006e1a2801a81f704fc33a8ed3133a1cb41dc8fee81f3044439740f18b76296206fc35906a20a6a06cc139021a000c5d040d187b63cda065c3d11e060e12064c0ad0e5d030e5f78240816309bc31140a387b633a202dc20307c2150453a87d10e6a03ea025c15f206e426a01ac3991e9d009629685e2801700d4005805f004a02c48098d750c3a31a46b5804b0732016c62f80a3174a34da051c3a702023ab40a58cfd18be028c7e540b1804a002c01a80b11e7e31a2058cd7518d235f46b5846f09b6415c7568cfc806f14ec090806e806b00d4005805f019e002c0588025006e319426d85bb13d502c60128037006a002c02f80b11e7e08e41b083d7074e499406c85bb245235b46b3846f09b6037a01bc00b18c6002c01a805f004a00dc6b78037213e32f41d0846f06c22f7411c80d91aee14e42d38ad119f204fc7698727251649ec699814910c102c684080c900962ea201bcd650f9632f41b08bdd04720e9c06c80c2806b002c02f8025006a02c401b901318c102c601b8e91244602c401b8c5f1976047c698814b0916317c55c813d0b762462058c0371aca317c06583d10161032e65e811f223634ca01bc0370472317c0218d6718ca427c65f8c5f0086012c2dd83d71d5a33ec0168fd522420d3c39780cb117a35fc48484f50a2614a445b80f91752245201bc0371ac902fe2d38d26806f317c6b881430cf601c4396875d222e103439788bd073e22ec27a8fb2806b009401b80250016017c01a8c6318be1f2c65e811f1a66052c05f40c3a16235da05fc04b21121cbc45e8bdd047213dc727923f0eae0e5c6bb840d072212bc22088a30d0d01f60839088806b002c01280370069010e23784db01a100de1eb9228806b1f2c1b58c5f1ae232f42378143005e0f7c43680728017009401b800b00fa00d46dc80430186352434d80bf1f06366c68840c3819242046d4844f0b920d846d48c8300963dac078839119ae05745e640438086352463b813700e21c9c3fe80bf99ae488c641404398ee36a40a581fb1906172451a813d1f26344201ac03500fa002c01b8043018602fc64340df920a2ff2021c04300fa)) (q (ReplayFast.packedGroup 6 0x39dc08687a912a23172032c02f00c9025609b81f0809700c404a804b029605a409187ff098a13647fc914d08a20bf40c34095806211dc02f802306da0f8c426801707aa31e43be92410129012e011805f02d600c402f80230472012c62c802f001e07f48b192b8809707d41f1801707aa11dc47a85ef1dda3a7c221817302da086c94f86c91c3a152454c817d0b0200740948242806300c402f80230096433c95c404b8046017c018810f04720274025816b01b230ca025c02300be00c411c810f013a05ac02581279d763282025c02300be05ac025410f82d6325204ec8ef257100c602f802304720e64018809d021e0f8c00b8195005e0f8c00b813518f2035c2d884db0322049c41a812f011e3da209ac3e3002e050c0c8410fa19e00c204ec03107c6005c0ba403180620f8c00b8aeb013a31cc64b8c9318aa373423a82c70a8204d204ec031013a035c1f18017142231e204ec03107c6005c0bf803123462bac01783e3002e027462d8c9d001e0b1c1eb80ab80e604d439381e9021d0276017836b013a1e8c62b409d87b20042018c3e3002e2bac018809d192d00c61f18017013a2e2c63c8c5b006211c462488ef01ee30d47c38d930cf213d42068ca503ea00e473c83670bb63f947f380ab031609240ee8b9f02e6442c0a24195992e42c46174057891e015a0c8d02f013a39dc64b9211193905d67f68127824e05d20bfc09710ca40bc04e8727192e30d49458c9c82eb364c04e923a812f316c0f8809c80bf017c634802307c61f2c92a8c2680bf025c011836d17e60f8c00b8c6b07b2008c0ba8c6702fe205c02f417f805e10ec2d2912082eb0f5423b873f02e9059e0b385e6812f0f8c00b8c6b00460db404b8c6717e631945088022812f008c1f1801718d631940178a3f189a025c4654175a482017c3d4919682cf005c8b1833b042e074c8f740ef802e110c8b1887b23de13641de81d3141a03ba0b1c87b1172136423284810e0205c490980510886458c43d84d9072a0ef435f81d30af23fcc30a8464822303dc0bf8ed502c6084a086c5db0d2e466c2bf91ab0a3a12ac27682ea81df3cbc277857880af0dac6c4913e8047015c630802320263192068c1571ce1015e02b802318fe08e40778ebb00ae08e40118c7f01de30ac1f18017190616ec0868c3f005a04441cb80d1190214ec4648aa90ce605d4643411187c6005c64185bb22850346016916d1d3e28fc01f815d008e0342086cb73021a32041d28c51023e4a6c637410d87b60f8c00b8c831fda04346cc80790f5104361cb8429201d03be077831f06c6040c71b83b5021903be0888c2b190a0f642a0820501de30fc01687d081df2dcc077411182223212099c54124ed015e11c80232026015c0998167188600b41f18017192a16ec29d88c922860d3c3398397023a46840bac5d506ce26e2099c0570266059e75d8c2e8267332c568813280af015c0ba8c2f02ce310a0bac057188600b464b83d92565015e02b8f9d1929015e02b8c4315ea30bc0b3c417219e324c35a903b18a9015e64b83b700ae30ba099cc7318aa047c08e8c9280f72e4c03d412582ae218a077c429163205546cd883b0ee203dc5f28cff088a11940778f51070e0b22091c169237504861e884331d721f9c25940999e62405434c831680a71a6404c4023804604cc630812300a6313409c83e3002e309c0928c6918ce04843fe8a7c82470f8c00b8c690b7600dc0ca405387c6005c0918c6909163fb476581611876017c0168052824731a40918c668267008c6358c61032205d46348133189a11c409c816709b60652099c191032a06445e7805118d6122c26d846f02ce04cc0b04175804631840c88175032b23b4633417598d63e7424581610b6205d20c8c191024a319a0c8cc2718d608641028541104216c4558418d8f5e1f1c4d8417f828e3982080c1010b22194c87141798ede39020a0c39f244904ce5958119039a4732092c2390239048e01b812187c616942df800a8133176c1834011827211c4008404386720332011c02300863aec04c40f19d823bac39392a480970f648d1804a813308e401180430916105c18f90cf202e1ad4142815d0246050404c843901e2312464e8bad18b503c62458417219e405c18f82850246050404c84390d6a05740fe83d9024a04c4090812f01e20e7c5f0850517461f1c3d785f28243105c86786b502ba122c18f81230282405c142809908720f6409281310a7207f48d1839f17c214145d187e30fca1f14090874b18ad04c664d8c590f92311a092c48b082e04cc12b4123a19e0d8c245805702b63d6a078c48b17d64682054c7bd117a19fa02bd017073e04c45f0404b891631dc62c8aeb00231504163801120a1010e11c80f1008602a40258057024616ec2d285c51946049408e8c9a824b0f6c1ae812515a2311a092c4db027e00b44098237072e19cc4dc4057815216ec650404b847203c402180a90096015c61980370249015e08e805680f339dc60a81f100e1015e0bc803707b6122c02b91a318ae01e460a87270f523acc1f581f3113217548d0405796fe2bb4622813f1d32015a01bd09b0f5239dc01b4179823a2e1c1ed8c9b0302426c3d3928b15da3162025c043186a05fc1ed8b8b09b6426c86a87a718924a2c5768c5a808702a40218cc5023a02a402581238b76) (ReplayFast.packedGroup 6 0x1ec201bc0190056017201ac01900562dc45b980450a9e31fc01a84db09c232046438443006e321435d8fe31e1e27cc5f885dd02da11fc7f988d10536194c232871112ae260c5ab4037803200ac01b8c2b07b6008c63f803509b6320451f8c5108e20114442805f0f4e454a01ac02b003201140118035006f00ac00c8c7f008a008c2e18021006e3202010c02b003200849068c84806b1fb4615402ba02600d404e802b012e012a04ec03507ae0ecc00c8023008a170c0518c9311a6035c01e8ad1154a0272051c8ed012d027601a83b30762006401180450b86237a01ac39f1d0a00640118045006a00ac04e849b185d027601a802b013a025e00c8023023a23a451f8b5d16f207fc5b2803f210e37b4772402b80560e7c42887050032008c02285c30442153c1f1805111da42bc5f086212342111c22086d1001600cc2c9859111a23d5c04288c30ca604043888aeb0ce6023607c8070806b006401180450c9a417c01a802d012e332c62180450032008c326802d20be025c046809d8032008c02285c3093600dc61840978f5239dc03881f11dca025a046cfed0936308a01ac0190046011482f87a91cee1d6c03c8bcf03fa03a2015c0350032008c02280b5011a027416c890b00561a0204ec0a30032008c11080450a9e0f8c8d086d1013902361cf801900460114046811c816b028c00c8023044201142a783e31712047405a40358032008c01a80190046028c11080450a9e0f8c47680b5993a02ae26f809c814702d405183d907ae23b464e40a3816a006401180450b86193482f80a3005a1ea43d783b908da39dc3eb87650f8e15542ab8071092204bc05d91c3015502d600c8023008a170c04987a90f4e39dc3eb87331faa01bc0388001000e02f45fe8c3507b602d205ec12f077211b42ab8491017637fc6118121185d02ee6248121192d02d600c8023008a170c04987a91cee03f403740ab8032008c02285c3045a14545d140a38032008c022811b20bd02762f2800a81331ebc3d387c70e66038a04bc019004601143f68c2e811b017c5ae4045808a006404b90131905011604b8c95011a30cc1ed801900462e1c64180e1013232842e480451936060484d87a90f4e39dc94590fb18b231dc21a85070325011600c8097170e320c07080448133025c00c8023011a016c6194097811a3c7c00c802307c6005c615805b1909024e00c802307d61db41ed8c34811b01448d3801900460234641803d006a32842e48093012e0b6464a409799360f5c00c8c8301c2426c0c087a91cee01c487d8ee5025e31dc62c826b02ee143c08c4093803202344768c82811b0f8c00b8019004602341108140811b0f8c00b801900bb008c642803580ba0f642db80351e5900861ec802100a245b40c683e8804300642e48022803300648a4802107c6006411087cb112630ca041c1551c6e10a407b80390ee202ec0c28f99004e0cbc066405f9c4a3bcc01f85051bfe3ee405a40578102005407a4035872e2fd45f0402187c6005c02b80190106006411083e3002e015c0108167175e3272010c3e3002e015c0178019192e017c0108c35011a00d4624408d87b6054c07b9045194a172c270873d02f500861cc805f07c6005c02b8c97005e3d3c624808d193a008483a408d80be015c1f18017192e00641108f4f1892054c0b88fed18b604e46c980f70886103405e850909b2045c077405f87c6005c02b801900be020e8a48c3480bf0e641f1801700ae325c63c90fb1cee1ea4396875d0286153c07091251e9e190c7af8c9d189213d424f840d22c605c422180f702c6329202bc39914ee0062029ce2500aa005400f88510906053416688ad0189012e1ed83d71861006600c805f0046012c029839907c6005c02b40538732014c02bd0cf04b5014e1cc815103ee433c0a4835d147e028c04c819100a6020c3d487af0f1e1f1c1b98d1d09ea1dfc922923b0b62015c64981331931012e011839907c608e4011805f0032012c04680171012096a046c3991012096c0ab86a322ae07dc4c483990146020c5dd87a8810744fc1f38c9d09be3292025c05f0046012c75d839907c6005c12d404b8032017c01182390096043c041816b011a0f6c619408d82d6316477e8ca08107043c20b86b5063e020c0ae83d7011a0e5c857843900ca05ac098408d9a5a13d4049406582a64102025c01900be008c1cc809700ca054c0fb802f0096325c465886f0d2501960328c971e9e3122032c097005e44fc3d48e7711963b3c621404b87b200bc2d89141206613d4263403188fa053c545401980be008c11c8031009601941cc80192316096a00cc14b08fa0f8c00b83d51e8e05bc051801901ae30a463c81c313ca150410285b5011900661cc83d502de11f40a58f4707c607d400c85a5013a00bc8a18c31184630dc09e84df146502760a5847d1f4e38f416b85ff0749020e0b58c9a80cb012c018805f00460f8c11c8065189e035c42683d708ea005c63c85410f061ce40418c29040a3e02041c3e3002e31e406b8c4f06d615049108727005e2dbc03980830d9d0196025803100be008c11c8399012a00bc1f1806504b6005c0fa80a300e63e1c73b84f50f52466c00c85a522860f9461884df186d019604a816b005e019462c8c9b07ae11d400782c70155019604a802f07aa07d40328c5700e6))) (q (q (ReplayFast.packedGroup 6 0x26c751806d02360ea4681806700e101b675183a30093340c01240099d460e5c6818008801b1b945294009872e006c016809b004a01c409f807d0236019c6348b81170a2e0c03687270e561ccc39d8dff0156003408e87990f36326c3a387ad08e6002429e804880cf026c00d80670235021e09f88c109ea162a03ec02d072e0094038806b003201bc6354049881e0122037c02d00de1c9c00c807d01ba327203ec019003632145c4811c80e303e400c8c96804b006c012911f18fd009692c802500d6006403b8ca480d7006465040258036009488f8c82804b496400d802500cf04fc2d38e990b15009603b8c86804711c4237804b147e027200dd0b11d46006c1b6801d00f231ac0b591291941006e1b6801d008200947518c9700ce07fc74187f70b4a3294011801b18b631e47c191571939019e1b6801d1d4600b47ec8ca080833a8c03c40259e9e0e5c76980410e5e1d946fa83cf07e21694012404186da00746fa8ea309ee3282004c0090082029407380a680c33a8c077807880bf0ea42c54021812e0084025405d80d2021a007c201094e000c0074019803a447c00b8019004f3a8c05a4019803a0064751801f819a047200cc0610182007c013801900e21cbc393871b0e92017c02e810f0145017e03080c1023e007402f8d41003e012a030c05f15a2007202fc01f1d46012c04b8ea31f060272013c01d1d22009c58f8425003e017c39788bd08ee00f40304027803a1094013803b01ee3de437e8910804f00742128e91003e017c39788bd018a007401383d1007a10c456084fb1cfe018629d80ca80bf286c04b4027817602f47c1805e803f28fc7518017016a007c0a080af0279007e00e839f002e019c05a801d007a08840e2911b00d6005c3828851003e0d9c2ea8027137202cc1de83bf00c20e0c28087530d5a158435b859f0e2a194c7d54061a2362d8c2ea83670442071420d842b01da1d4c2cf87150ac2083492b401f80ce007488d8ccb008a007c04b402786ce0e7c2ea81151371007e03b8036803b007403e8026803b007401383a3022e0ff489c801f026e320a013c129003f007c03e801f003a005c3c080b509ee393c3ab83972069007e03a801d00c20e8c08b83fd004e44e402c801f1936325462c8ae91735007e00e806100b244e41d183fd00ea045c01380b115d2422439387490e5e1c6c04f8c57003e043c06b401f87460ff408b801e813f016489c83a307fa01d408b80270162027c84480dd0e4d02c689c809f06d6315409880f4813f319c6268b9d18c9016607b8ed50746051c04f885100b1027e01980fd2321016602c82850425018600e8075027a3a8c06680c5010642240228727251604440254043821a0182013c0f70062425c013403182aa10a44f14027807203dc0aa883b08520f340188d9b241609c45f28f4b075e1a9c01385d3013e010c0c3401f81ee2b9412c801f01d609ac8de815301623a8c1d1885107261c143a180df0172061c45081e680c7088411c815306ba03ac031818702e64a7a087d285027503ee1b58edc803b043c00e407d8746110c0ac40778a7604ca00ec14d02be3a8c03e8c83187e31845b98b71074600b403787050e4e1ccc09a84431c4a007401f8c7f0b7a01dc64380fb081a2fc47f990c080fb01f46348c470296326c00e8c951bea3d3c76985250a5a04b20a5c3a3005e052c64a846f20ae137465185d307f1052e1e683df03fe1f447c18537111e316203ed1c5187601f427b801d014337d4632401d8746389400e83cd1d063bb423b858e80fb30ec633836b0a76100c62680a109ee3194741814b0b4a01f20afc14d1d4602d404c8097006a14fc7ea41599de6432468241518a76053e27b85bd1c45053617b8f1501c5051624d8c6a813f299404f400b8b4a170400541318a7607fc09841419d4600d209ecea3013904de6308135815e3202099c5b9133900c61e6803082630f7c23a89530c3101de83183bf0ba61aec48f807712dd02ce81280b281930324844407b87c208144638005000201ea094cea30131048e3c68d1c8243016c630411b81d200b461f407f82be100c44d800d00fd04668388c4c81a7469c069402387aa008a06ac5ad01a902ce01e80b281cb0a0c07241179be2005a087cad9002d04362e78016820f016c01a4101808e0274025840302be212a07ec3bd07e103e66328107192903d689c8c9281e71c541a6871681df00d408380b481d331840838c8281c702d40b58098803300640cd40e18032396206cc01909cd033600c8b74818b00645bb40c1803231c205ec019180502ee00c8bb0816b006464640ab80320e6a051c0191b75027600c8c8a8133006463e409780323102049c0191b5501e600c8c8e80bf00645e5405d80323542025c01918a5011600c8c88806f006464840358032318a015c0191859008e035847d22ee4532010c02d001d00667518019005601140118021018230aa010c037006a00640158b73008a008c2e182210a9e0f8c0108c8107ae012c26f8c87001603cc1cb912109e600b461f83a502b20254637404b803200ac0108c8107ae008c022803516e6193482f802d0f5230fc1d28078806f006401580450046170c110854f07c632141ec804b190200dc61580990156024a025c019004600ac64280371856080c01a80450b863a7c02f815d072e) (ReplayFast.packedGroup 6 0x345b888ee801b0264006912d190500360358c81013200b42c2806907ee277c0488c87001a0014037d0e7013101b6028802c801b1acc2d2853907ba122c23784dd0cea24345a2800d10722ce2035c099079e320c64083cd000a11bc1ee8539005a405c35a90cf03fa05746288ae901e1019e33b85b90119008e0178471082229b40458023112e029c25f80c705460362032c72f117a383a030c5bd00c200b429c912f010e00a2031cea3005a44bc769802880c33a8c0244053858e014a027c04f010a47e40c4405f95462afc3788aae80b7001464b40558c124342029c53b0cfe11c438e400b8a9e002a000c001186501260008c34808b000461340418002309201ec001185d00ee0008c28806300045af402d800230aa015c001186100a60008c22803b000461b4013800200aa008c01300220004015809901c61f2a009c013003a027200fc103031606141ac815a803b000420b802a80270044022846f002e01e41ee809906d615043d2875f1b021c9c00986250069004e0008099005e0dac00b80790f4603046c0878d005607dc00980370bb6368427a8373072e2f8444a91310945004e000809906d6005c03c83dd08de15041dd87c50056486c012401180223c7c05a4011800201140088097005604fc00980c1168e1cbc393871b0e92043c867804a80270044022801f0002025c016813f013a11bc0158069019a14ec039872f0e4e1cb438d875d1dbe014480b86b5073e2f6c01b8afb03fa05745f080db1f8607bc31f87ab0026063c162804b06b6098c01e8fb1005201e408980d30629004600f80450002027400e802b019a332c0258ebb063e01e403283dd0022030200ec42d007600741cf8382803b00c400e8017016a13d429d8035002e02d400592988063332c574401d800200d404e846f005601e4028839f1f3a0e4c05a850501a900167518045003a3194002912d192900160008c2f0a82405c0fe80510082324c1ee80310fc61f1c73b875b03da07bc002801300e61e74085903d18a901060008417185d00c60008c2f003a31940228541202e07f41ee80151932177c1fa8c7f0b4e162428284ad17c1009e0b883f707e6458c02782f1042e47e422a9042803b3a8c2d9801d192a009c39788bd1bf213d401884f718fd00c602f8044804f01147ea9089188644bc63f401d808a0074100822f0ec639dc844911518fd0076022801d18e607e43fb8c9904421614100897902f2009c3f18e770eb642246fd883718fd009e00082010a8230bc74a84171925007602283450fee326200dcab70c1217e427c8478801b1dcc3cf88110fc6003200cc3a924b1005629c801c801b161c28886fa80130e8c7794001800244a40008ea30036003400480ff008900267518009012d00367518009012e3a8c006804b018a00541f0801b00b6004401a80c101ee018a006cea31fda006a000c01900023a8c00d8009016a00c46234001801a00547518009004e00046238c3b0a6a032427a805f0235000601380151d4644bc0208049000200bc6ff8c83015a1cda024c027225e003400a8ea3216203a2020c027225e3a8c00d800d002a0f84630810918d231940178539017e317c1d180530231009e00680151d46041a006cea3001a006464a400d802a01ec751801b0012311c7f6800d02ba01d47518009188e02d48978c8304b62ba41cb802f1d46006c00a83e1142a3892006c0751d46002462380b5225e320c12d8397001a006a00cc07b002b0064751802700360024624912f190a3fb40188c9715d20054650803f9c9e13dc1cb90350f2d005675180270036002462480f7007e43142218e251de611a4165801500aa1114445403f8746009e00c8040804b11bc826401b804a006c03d80b50012025c7ce90b10131009601290b10035009600d807b001200946239115187d009600d912f19060e8c5f681208037006464e802500d6009c0048c4901ee00fc8de801a807f002462480790c0e325c8978c8521961fdc652402780f20024624912f190a00bc64e807518b61a0c0418c96804b006464e80190012312403c912f190a0f7c0b58144804700b409f8f4c803b16a474a400da19221ea004cea3001a002200dc01918f1002600d800900460f3c701801d02423212011cea300360264006cf1f001300940138539001200b42c28061003601d478a80990046011488d842507a2011c01f803713fa03041ae8157051a1a84068810110e6027445086b310ce003201fc00900360094016858500c2009c78a80990046011488d804b07a2109429c908101822d1c7c1872f013a22f46848673251d008e004801b004a00b42c28061004e3c5404c8539044208e41f0811d013a008c025820500fd008e004801b004a00b42c28061004e3c5404c839f017e03041ae85a7027e08840a4802310b6218442b80ab0bc21e6c368834a804700240168025004e16140308f150046030a013c009004d0096004801b003201e479f80928013006c00480191d4632141d4803f1d0a009201fc03f0032006c0048ea3190a0ea40168c6b00923a1403840499d4601ba01fc0091d4601aa004c06707c2002400d802d1d462e0c64183cb0752340c024807118d204fc1018ed30e5e1c9c39687c70e661d746ff8fc5007e04744488efb19361694282846f0b1a130457c849d256e0df2033c01b005a)) (q (ReplayFast.packedGroup 6 0x1640244013802e003c000853b000a0114003800d210200f40098029074600540078017000200140a780448027003c0069081007a460c0078017000214ec002804515d2004c014800b0006007c03280728027003c57480410da2005c0008005008a002401580070746004c00ac00314320182009ced30e5a1d74395873b0e4e1d24398802301f5003e0028013001e469c00d881f02ca051c02b8c74801f005457480070012001400b802103f600946348c9b18b231dc163800f05ea328465185d3025625f2012c013000e44bc010801515d214ec001801f00e61cbc45e80250cf613dc2ac4025800a3ebc62f40218026003490440158022001400b8c65192a0054001853f002a00668448002802b002c009c007004200440038009002e0dac0098c9b192a311c2378ed31e9e415c393839709ba3ec41fc8ca30ba63282009c013005e0044002801500e61cbc45e84f71f5e028200ac013219e011a009c02f0022310c29d80131c1a1f7c028873100e640f45744013800a16f461d4011a1ce001a005d12f000f005c05a853b001a00440028017000e1f2c00183d11ff2002c3ef873114363ed404b400b800a005c00387cb000600d405a80090016033406280110aa6003600680131a060052009c40d072e0e7400940158022008400a840d002e00646508ac30092016c002813f15d2006c6244019802a016c0028017003200040128027004a005402d8009002e006464d846f00220004034802f170e2e0c206800500e61c9c39687490eba006c07b849d18b21374651804d02ba416402883ab202e022401c92310fa5009600b8019002a016c6238541002e04fc0048c9b06d610f46af4019a546005402d8009000a009400c802b004f006c5744025802a016c012812f000a2ba40b2804e804b04fc014401987ba005402d846f003216b43f0401b965640f40b2904e803300540048005002e319c0228b6b021231a4635801900b600940138003003604bc0b081430072023c62f8165199e03ac02b805c804f001488f8034804b00240028c67002e31a401a8ae90036008688f800280370f7429c802f1e3203ea00cc40d000a005c634801518d614e40048c6707ba1094001836b000a01140048c67006a462c6818c4d072e46640914015881a003400a8a190006174c44683f8801b001400b800700221f2c0064015881a005c1938015000200c400e8019007a0f342128429084e106400180291a5e13dc44780470f2d006600b8001001200ac3e087bf0e6242240314015a19e447c00191a7081a2ee41e68019002a0e5c0288e7b1df6405c310902a80332ee41e6911f064e31d44c1805500a239ec77d902b202d00565758d92801b10940014005802e001405a800d21ce3252006c017000a003400b80050002049c1ee846f002e001400080b501ca2e0c02886b515f605742a0911f0006007c1b587a30f3e31dc3e180251946177c1ab915b142500160028011223e00da002c005004200641078015002e006c2f04021a02e006200dc3cd02d6447400140158032405c6ea801701c6446c002803303fa005405b80c0802b03144888020800b006400480171d06031406680e3000a446c1b38015202e07f4079801b0582033c7f380c102aa008200dc0cd063d005663a81e10495001600c8ebb1d06001400b80e307a20064004809d00d201e429c83dd0d6616a480b90cf012207f4025891b241e005200cc01b000e006400b8043003a009c01e8007225e01dc01440278036437c003401b8086005e894801700f21504004813d07ba004400d8e9d0182002409e8011000e000c8c5836b00960254070847520a1006e894801107aa0314066801a80273d7c001400d9936002620b8067005a004c0068ad9082e004c7518027007e00a47f68ae9205e1cb43ae872b0f220104238802f001a03dc1d187f708860024807801d08d20b2c206842f0ff6219c1b8849d09421e5c1a3852d0ce61b5c02f403f804e004c00683cf25820fca009c013082e014c7518044802728fc20b80131d460102009c41700d6004c013813900ce00fc016cea30059004e20b801280d7105c009841700d63a8c014406b804e019c75181510005019e88f800c80a7003488f800d225a105c7518043800200de0b58002804f105c0138ea30079009e873800c803f00bc00140139d460002006c417000f3a8c00940059d4600da001c00d18a2001c002806b1902000c6428099005a2dcc5b88e8318ea260c61f8eb102ba007a006c007000632140168b7316e231d40a4816506b2040c0c1400798de026400383cf079a320c63f81430006321401680511d7631842de8053207a3142003c09907ee00160018c850b4a010c0038c7f001a0014637400d80d6320404c8003190a174c643800718fe1374021867508de00b45b98b7118ea382c4c18c3e800f000c642802d1d022dcc5b89021024a00b404c918b000632142e98c87008631bc04a8066800b02a40358c810132000c64285d3154e321a001c06f000a161404c802d00d2000c1e78007190200342ec8c87012213746ed400da2560262003c099079e0fdc04c83cf0bb200b404c8585001a009a001cc83005a01ac640800318a2059435a802c800700b4001815d00da0202001c10500de001423783dd0a722ba4760872700e6000c0038f2080d7105c016400d805a) (ReplayFast.packedGroup 2 0x3a8c00b800f0002001402285bd002e003c008803d000600ec40780008007005c00780010a7600140228007001a004c00e85c1000600f41e68ff9240a19cc2ab87df0e62286c014800b0031000e00b800f000200140228013003a170429d80090056001c77b899d0faa1f6c014875d00163b7c0018ae91b02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29750 : (runProg 6 (evenMask 217) (s29750,get4 s29750 0) p29750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h21 h22 h38 h52 h72 h80 h82 h85 h99 h103 h108 h112
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s29750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1152 21),(R (R Z4899 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2096 121),Z6606,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4270,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1379 91),(R Z5218 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),(R Z6843 u4 4),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3182⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4654 u112 112),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1537,Z5659,Z1537,Z1537⟩,⟨(R u82 Z2587 82),Z7238,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3295⟩,⟨⟨(R u80 Z815 80),(R (R (R Z4803 u8 8) u22 22) u72 72),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1761 u97 97),(R Z6017 u4 4),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2804,Z7677,Z2804,Z2804⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3995 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1201,Z5078,Z1201,Z1201⟩,⟨Z2150,Z6712,Z2150,Z2150⟩,(R u57 Z2954 57)⟩,⟨⟨Z475,Z4370,Z475,Z475⟩,⟨(R u27 Z1396 27),Z5354,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2354 u38 38),(R Z6881 u4 4),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3203⟩,⟨⟨Z657,(R (R Z4733 u8 8) u72 72),Z657,Z657⟩,⟨(R u27 Z1559 27),Z5751,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2657 52),Z7278,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3337⟩,⟨⟨(R u82 Z920 82),(R (R Z4827 u8 8) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u99 Z1848 99),Z6158,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2857 u103 103),Z7731,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4094 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1245,Z5123,Z1245,Z1245⟩,⟨(R u108 (R u99 Z2198 99) 108),(R Z6756 u4 4),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z510,Z4466,Z510,Z510⟩,⟨(R u91 Z1430 91),(R Z5431 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2392,Z7113,Z2392,Z2392⟩,Z3251⟩,⟨⟨Z690,(R (R Z4763 u8 8) u72 72),Z690,Z690⟩,⟨Z1606,(R Z5850 u112 112),Z1606,Z1606⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7352,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3433⟩,⟨⟨(R u27 Z941 27),(R (R Z4853 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1893 101),Z6246,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2874,Z7809,Z2874,Z2874⟩,Z3750⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4175,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1331 u18 18),(R Z5175 u112 112),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z6819 u4 4),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,(R u121 Z3136 121)⟩,⟨⟨Z565,Z4550,Z565,Z565⟩,⟨Z1501,(R (R Z5491 u22 22) u112 112),Z1501,Z1501⟩,⟨Z2449,Z7151,Z2449,Z2449⟩,Z3272⟩,⟨⟨(R Z747 u16 16),(R (R Z4786 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1648 80),(R Z5962 u4 4),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2784,Z7640,Z2784,Z2784⟩,Z3545⟩,⟨⟨(R u82 Z1026 82),(R (R Z4879 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u37 Z1974 37),Z6482,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2906 u116 116),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1181,(R (R Z4903 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u121 Z2109 121),Z6618,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2942 121)⟩,⟨⟨Z406,(R Z4314 u22 22),Z406,Z406⟩,⟨(R u91 Z1383 91),(R Z5313 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,(R Z6857 u4 4),Z2325,Z2325⟩,Z3188⟩,⟨⟨Z622,(R Z4666 u112 112),Z622,Z622⟩,⟨Z1541,(R Z5689 u112 112),Z1541,Z1541⟩,⟨(R u99 Z2636 99),Z7247,(R u99 Z2636 99),(R u99 Z2636 99)⟩,Z3303⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R (R Z4807 u8 8) u22 22) u72 72),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u99 Z1800 99),(R Z6022 u4 4),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2829,Z7686,Z2829,Z2829⟩,Z3619⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4010 u8 8) u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1219,Z5085,Z1219,Z1219⟩,⟨(R u108 Z2156 108),(R Z6737 u4 4),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z488,Z4390,Z488,Z488⟩,⟨(R u27 Z1401 27),Z5378,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2374,Z7043,Z2374,Z2374⟩,Z3207⟩,⟨⟨Z668,(R (R Z4749 u8 8) u72 72),Z668,Z668⟩,⟨(R u27 Z1572 27),Z5775,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2661 52),Z7286,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3373⟩,⟨⟨(R u82 Z924 82),(R (R Z4836 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u108 Z1855 108),Z6170,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2861,Z7745,Z2861,Z2861⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4118,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1251 u72 72),Z5136,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u99 Z2207 99),(R Z6762 u4 4),(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u27 Z522 27),(R Z4486 u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u21 Z1456 21),(R Z5452 u22 22),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2404,Z7122,Z2404,Z2404⟩,Z3259⟩,⟨⟨(R u80 Z700 80),(R (R Z4767 u8 8) u72 72),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1629 u16 16),Z5854,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u101 Z2734 101),Z7359,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3441⟩,⟨⟨(R u91 Z970 91),(R (R Z4857 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u103 103),Z6256,(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R u101 (R Z1904 u97 97) 101) u103 103)⟩,⟨(R u52 Z2878 52),Z7816,(R u52 Z2878 52),(R u52 Z2878 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4194 u22 22),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u82 Z1348 82),Z5180,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z6826 u4 4),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),Z4586,(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨Z1507,(R Z5496 u22 22),Z1507,Z1507⟩,⟨(R u57 Z2490 57),Z7165,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3276⟩,⟨⟨(R u80 Z754 80),(R (R Z4791 u8 8) u72 72),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1654,(R Z5982 u4 4),Z1654,Z1654⟩,⟨Z2792,Z7647,Z2792,Z2792⟩,Z3564⟩,⟨⟨(R u21 Z1055 21),(R (R (R Z4884 u8 8) u72 72) u112 112),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6514,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R Z2910 u116 116),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3887,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1193,Z4938,Z1193,Z1193⟩,⟨Z2135,Z6626,Z2135,Z2135⟩,Z2946⟩,⟨⟨(R u65 Z441 65),(R Z4334 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1388 91),Z5328,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2339,(R Z6862 u4 4),Z2339,Z2339⟩,Z3195⟩,⟨⟨(R Z643 u5 5),Z4702,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1547,(R Z5734 u112 112),Z1547,Z1547⟩,⟨(R u52 Z2649 52),Z7254,(R u52 Z2649 52),(R u52 Z2649 52)⟩,(R Z3313 u112 112)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6102,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨Z2837,Z7696,Z2837,Z2837⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4038 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5093 u22 22),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2160,(R Z6743 u4 4),Z2160,Z2160⟩,(R u121 Z2978 121)⟩,⟨⟨Z498,Z4430,Z498,Z498⟩,⟨(R u91 Z1422 91),Z5403,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2379 u112 112),Z7051,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3211⟩,⟨⟨(R u6 Z676 6),(R (R Z4755 u8 8) u72 72),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u91 Z1586 91),Z5783,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2665 52),Z7333,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3380⟩,⟨⟨(R u82 Z928 82),(R (R Z4841 u8 8) u72 72),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u37 Z1879 37),Z6202,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2865 52),Z7756,(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4138,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5146,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2253 108),(R Z6769 u4 4),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u91 Z544 91),Z4518,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1483,(R Z5462 u22 22),Z1483,Z1483⟩,⟨Z2427,Z7129,Z2427,Z2427⟩,Z3264⟩,⟨⟨Z707,(R (R Z4774 u8 8) u72 72),Z707,Z707⟩,⟨(R u80 Z1635 80),Z5862,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2758,Z7372,Z2758,Z2758⟩,Z3449⟩,⟨⟨(R u91 Z979 91),(R (R Z4864 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1936 101),Z6272,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2889,Z7840,Z2889,Z2889⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),Z4234,(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u82 Z1353 82),Z5188,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u37 Z2285 37),(R Z6831 u4 4),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3155⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4614,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1516,(R Z5505 u22 22),Z1516,Z1516⟩,⟨(R u121 Z2529 121),Z7180,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3280⟩,⟨⟨(R u80 Z759 80),(R (R Z4795 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1734 u38 38),(R Z5990 u4 4),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2796,Z7661,Z2796,Z2796⟩,Z3572⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R (R Z4888 u8 8) u72 72) u112 112),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R Z2058 u103 103) u112 112),Z6538,(R (R Z2058 u103 103) u112 112),(R (R Z2058 u103 103) u112 112)⟩,(R u57 Z2924 57),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3986 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1197 u85 85),Z5065,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2144 108),Z6672,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z455,(R Z4355 u22 22),Z455,Z455⟩,⟨(R u91 Z1392 91),Z5334,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,(R Z6873 u4 4),Z2348,Z2348⟩,Z3199⟩,⟨⟨Z650,Z4718,Z650,Z650⟩,⟨Z1551,Z5747,Z1551,Z1551⟩,⟨(R u52 Z2653 52),Z7267,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3322⟩,⟨⟨(R u82 Z913 82),(R (R Z4822 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u52 Z1830 52),Z6130,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2850,Z7722,Z2850,Z2850⟩,Z3652⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4078,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1236,(R Z5100 u22 22),Z1236,Z1236⟩,⟨Z2170,(R Z6748 u4 4),Z2170,Z2170⟩,(R u121 Z2982 121)⟩,⟨⟨Z506,Z4450,Z506,Z506⟩,⟨(R u91 Z1426 91),Z5409,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2385,Z7107,Z2385,Z2385⟩,Z3240⟩,⟨⟨(R u6 Z680 6),(R (R Z4759 u8 8) u72 72),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u91 Z1596 91),(R Z5842 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2703 37),Z7342,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3390⟩,⟨⟨(R u82 Z932 82),(R (R Z4847 u8 8) u72 72),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u37 Z1885 37),Z6226,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2870 52),Z7767,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3743⟩⟩,⟨⟨⟨Z181,Z4150,Z181,Z181⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5163,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2263 108),(R Z6776 u4 4),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z555 91),Z4534,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1496,(R (R Z5481 u22 22) u112 112),Z1496,Z1496⟩,⟨(R (R Z2433 u103 103) u112 112),Z7135,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3268⟩,⟨⟨Z716,(R (R Z4782 u8 8) u72 72),Z716,Z716⟩,⟨(R u80 Z1644 80),Z5871,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7385,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3517⟩,⟨⟨Z989,(R (R (R Z4869 u8 8) u72 72) u112 112),Z989,Z989⟩,⟨(R u37 Z1961 37),Z6454,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2899,Z3813⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4250,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1369 27),Z5192,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2307 101),(R Z6837 u4 4),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3174⟩,⟨⟨Z605,Z4634,Z605,Z605⟩,⟨Z1527,(R Z5544 u112 112),Z1527,Z1527⟩,⟨(R u82 Z2574 82),Z7230,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3284⟩,⟨⟨Z776,(R (R (R Z4799 u8 8) u22 22) u72 72),Z776,Z776⟩,⟨Z1752,(R Z6006 u4 4),Z1752,Z1752⟩,⟨Z2800,Z7666,Z2800,Z2800⟩,Z3595⟩,⟨⟨(R u82 Z1139 82),(R (R Z4892 u8 8) u72 72),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u112 112),Z6550,(R (R (R Z2062 u72 72) u103 103) u112 112),(R (R (R Z2062 u72 72) u103 103) u112 112)⟩,(R u121 Z2932 121),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1158,(R (R Z4900 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u121 Z2100 121),Z6610,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4278,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1380 91),(R Z5221 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),(R Z6845 u4 4),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3184⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4658 u112 112),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1538,Z5674,Z1538,Z1538⟩,⟨(R Z2588 u116 116),Z7242,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3297⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R Z1762 u97 97),(R Z6018 u4 4),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2805,Z7679,Z2805,Z2805⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3998 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1206,Z5082,Z1206,Z1206⟩,⟨Z2152,(R Z6731 u4 4),Z2152,Z2152⟩,(R u57 Z2955 57)⟩,⟨⟨Z478,Z4374,Z478,Z478⟩,⟨(R u27 Z1397 27),Z5372,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2355 u38 38),(R Z6882 u4 4),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3204⟩,⟨⟨Z660,(R (R (R Z4736 u8 8) u22 22) u72 72),Z660,Z660⟩,⟨(R u27 Z1560 27),Z5752,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2658 52),Z7280,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3339⟩,⟨⟨(R u82 Z921 82),(R (R Z4828 u8 8) u72 72),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u108 (R u99 Z1849 99) 108),Z6162,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R Z2858 u103 103),Z7732,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4102,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1248 u72 72),Z5124,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 (R u99 Z2201 99) 108),(R Z6758 u4 4),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z511,Z4474,Z511,Z511⟩,⟨Z1446,(R Z5432 u22 22),Z1446,Z1446⟩,⟨Z2398,Z7115,Z2398,Z2398⟩,Z3252⟩,⟨⟨(R u6 Z691 6),(R (R Z4764 u8 8) u72 72),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1617,(R Z5851 u112 112),Z1617,Z1617⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7354,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3434⟩,⟨⟨(R u27 Z945 27),(R (R Z4854 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),Z6250,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2875,Z7810,Z2875,Z2875⟩,Z3752⟩⟩,⟨⟨⟨Z191,Z4178,Z191,Z191⟩,⟨(R u82 Z1344 82),(R Z5176 u112 112),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z6821 u4 4),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z4558,(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨Z1503,(R (R Z5492 u22 22) u112 112),Z1503,Z1503⟩,⟨(R (R Z2457 u16 16) u44 44),Z7158,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3273⟩,⟨⟨(R u80 Z751 80),(R (R Z4787 u8 8) u72 72),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u80 Z1649 80),(R Z5963 u4 4),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2786,Z7642,Z2786,Z2786⟩,Z3546⟩,⟨⟨(R u82 Z1027 82),(R (R Z4880 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z2011,Z6490,Z2011,Z2011⟩,(R Z2907 u116 116),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3880,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1182,(R Z4906 u22 22),Z1182,Z1182⟩,⟨(R Z2112 u97 97),Z6619,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z411 1),(R Z4318 u22 22),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1384 91),(R Z5321 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,(R Z6858 u4 4),Z2329,Z2329⟩,Z3192⟩,⟨⟨Z628,(R Z4670 u112 112),Z628,Z628⟩,⟨Z1542,Z5695,Z1542,Z1542⟩,⟨(R u99 Z2639 99),Z7249,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3308⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R (R Z4809 u8 8) u22 22) u72 72),(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R u99 Z1801 99),(R Z6024 u4 4),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2830,Z7691,Z2830,Z2830⟩,Z3620⟩⟩,⟨⟨⟨Z35,(R (R (R Z4022 u8 8) u72 72) u112 112),Z35,Z35⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5089 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u108 Z2157 108),(R Z6738 u4 4),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z491,(R Z4394 u112 112),Z491,Z491⟩,⟨(R u27 Z1403 27),Z5379,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2376 u112 112),Z7047,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3208⟩,⟨⟨Z669,(R (R Z4751 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1580 91),Z5776,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2662 52),Z7291,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3375⟩,⟨⟨(R u82 Z925 82),(R (R Z4837 u8 8) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1857,Z6186,Z1857,Z1857⟩,⟨Z2862,Z7746,Z2862,Z2862⟩,Z3691⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4123,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1252 u72 72),(R Z5141 u112 112),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u99 Z2214 99),(R Z6763 u4 4),(R u99 Z2214 99),(R u99 Z2214 99)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u27 Z529 27),Z4502,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1470,(R (R Z5457 u22 22) u112 112),Z1470,Z1470⟩,⟨Z2406,Z7123,Z2406,Z2406⟩,Z3260⟩,⟨⟨(R u80 Z701 80),(R (R Z4768 u8 8) u72 72),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R Z1630 u16 16),Z5857,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u101 Z2738 101),Z7360,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3443⟩,⟨⟨(R u91 Z971 91),(R (R Z4858 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1932 101),Z6262,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2879,Z7817,Z2879,Z2879⟩,Z3758⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4210,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u82 Z1350 82),Z5183,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z6827 u4 4),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u80 Z592 80),Z4590,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1510,(R Z5500 u22 22),Z1510,Z1510⟩,⟨(R u121 Z2516 121),Z7166,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3277⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4792 u8 8) u72 72) u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5984 u4 4),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2793,Z7649,Z2793,Z2793⟩,Z3566⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R (R Z4885 u8 8) u72 72) u112 112),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6516,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R Z2911 u116 116),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3974 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1194,(R Z4956 u22 22),Z1194,Z1194⟩,⟨Z2136,Z6628,Z2136,Z2136⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4342 u22 22) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1389 91),Z5329,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,(R Z6869 u4 4),Z2341,Z2341⟩,Z3196⟩,⟨⟨Z645,Z4710,Z645,Z645⟩,⟨Z1548,(R Z5735 u112 112),Z1548,Z1548⟩,⟨(R u52 Z2650 52),Z7255,(R u52 Z2650 52),(R u52 Z2650 52)⟩,(R Z3314 u112 112)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z4814 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6106,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨Z2839,Z7711,Z2839,Z2839⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4042 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1231,(R (R Z5095 u22 22) u112 112),Z1231,Z1231⟩,⟨Z2161,(R Z6745 u4 4),Z2161,Z2161⟩,(R u121 Z2979 121)⟩,⟨⟨Z499,Z4438,Z499,Z499⟩,⟨(R u91 Z1423 91),Z5404,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2380,Z7056,Z2380,Z2380⟩,Z3219⟩,⟨⟨Z677,(R (R Z4756 u8 8) u72 72),Z677,Z677⟩,⟨(R u91 Z1590 91),(R Z5798 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2666 52),Z7335,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3382⟩,⟨⟨(R u82 Z929 82),(R (R (R Z4842 u8 8) u72 72) u112 112),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u37 Z1880 37),Z6210,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2866 52),Z7758,(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3715⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4142,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5147,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2257 108),(R Z6771 u4 4),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u91 Z546 91),Z4522,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1489,(R Z5463 u22 22),Z1489,Z1489⟩,⟨(R (R Z2429 u103 103) u112 112),Z7131,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3265⟩,⟨⟨(R u80 Z709 80),(R (R Z4776 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u80 Z1640 80),Z5863,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2774 u38 38),Z7374,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3456⟩,⟨⟨(R u91 Z980 91),(R (R Z4865 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1937 101),Z6276,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2893,Z7841,Z2893,Z2893⟩,Z3764⟩⟩,⟨⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z4238,(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨Z1356,Z5189,Z1356,Z1356⟩,⟨(R u37 Z2290 37),(R Z6833 u4 4),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3158⟩,⟨⟨(R u80 Z602 80),Z4618,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1519,(R Z5506 u22 22),Z1519,Z1519⟩,⟨(R Z2537 u97 97),Z7182,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3281⟩,⟨⟨(R u80 Z760 80),(R (R Z4796 u8 8) u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1735 u38 38),(R Z5992 u4 4),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2797,Z7662,Z2797,Z2797⟩,Z3574⟩,⟨⟨(R u82 Z1132 82),(R (R Z4889 u8 8) u72 72),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),Z6540,(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩,(R u57 Z2929 57),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1198 u85 85),(R Z5066 u112 112),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2145 108),Z6678,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z459,(R Z4358 u22 22),Z459,Z459⟩,⟨(R u91 Z1393 91),Z5335,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2350 u38 38),(R Z6875 u4 4),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3200⟩,⟨⟨Z651,Z4719,Z651,Z651⟩,⟨Z1552,Z5748,Z1552,Z1552⟩,⟨(R u52 Z2654 52),Z7269,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3326⟩,⟨⟨(R u82 Z914 82),(R (R Z4823 u8 8) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R (R Z1840 u4 4) u35 35) u44 44),Z6138,(R (R (R Z1840 u4 4) u35 35) u44 44),(R (R (R Z1840 u4 4) u35 35) u44 44)⟩,⟨(R Z2853 u103 103),Z7724,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4082,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1238,Z5115,Z1238,Z1238⟩,⟨(R Z2193 u44 44),(R Z6752 u4 4),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z2998⟩,⟨⟨Z507,Z4454,Z507,Z507⟩,⟨(R u91 Z1427 91),Z5412,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2388,Z7108,Z2388,Z2388⟩,Z3245⟩,⟨⟨Z681,(R (R Z4760 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1597 91),(R Z5847 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7343,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3415⟩,⟨⟨(R u82 Z933 82),(R (R Z4848 u8 8) u72 72),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6228,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u52 Z2871 52),Z7803,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3746⟩⟩,⟨⟨⟨Z187,Z4151,Z187,Z187⟩,⟨Z1307,(R Z5165 u112 112),Z1307,Z1307⟩,⟨(R u108 Z2264 108),(R Z6777 u4 4),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z557 91),Z4538,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1498 u85 85),(R Z5487 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2437,Z7136,Z2437,Z2437⟩,Z3269⟩,⟨⟨(R Z722 u70 70),(R (R Z4783 u8 8) u72 72),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1645,Z5872,Z1645,Z1645⟩,⟨(R (R Z2779 u22 22) u38 38),Z7387,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3519⟩,⟨⟨(R u52 Z1007 52),(R (R Z4872 u8 8) u72 72),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u37 Z1962 37),Z6462,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2900,Z3814⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z4254 u22 22),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1372 27),Z5199,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2310 101),(R Z6838 u4 4),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3178⟩,⟨⟨(R u108 Z606 108),Z4642,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1529,Z5594,Z1529,Z1529⟩,⟨(R u82 Z2577 82),Z7232,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3285⟩,⟨⟨(R u80 Z804 80),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1755,(R Z6008 u4 4),Z1755,Z1755⟩,⟨Z2801,Z7673,Z2801,Z2801⟩,Z3596⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R (R Z4894 u8 8) u72 72),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u57 Z2067 57),Z6558,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2933 121),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1164 21),(R (R Z4901 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2102 121),Z6612,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4286 u112 112),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1381 91),Z5282,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),(R Z6846 u4 4),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3186⟩,⟨⟨Z618,(R Z4659 u112 112),Z618,Z618⟩,⟨Z1539,Z5675,Z1539,Z1539⟩,⟨Z2594,Z7243,Z2594,Z2594⟩,Z3299⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R (R Z4805 u8 8) u22 22) u72 72),(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨(R Z1763 u97 97),(R Z6019 u4 4),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2806,Z7680,Z2806,Z2806⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4002 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1208,Z5083,Z1208,Z1208⟩,⟨(R u108 Z2154 108),(R Z6732 u4 4),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z481,Z4382,Z481,Z481⟩,⟨(R u27 Z1398 27),Z5376,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2365,(R Z6883 u4 4),Z2365,Z2365⟩,Z3205⟩,⟨⟨Z665,(R (R (R Z4744 u8 8) u72 72) u112 112),Z665,Z665⟩,⟨(R u27 Z1564 27),(R Z5770 u112 112),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2659 52),Z7282,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3341⟩,⟨⟨(R u82 Z922 82),(R (R (R Z4831 u8 8) u72 72) u112 112),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u99 Z1851 99),Z6166,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2859,Z7742,Z2859,Z2859⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4106,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1249,Z5125,Z1249,Z1249⟩,⟨(R u108 Z2203 108),(R Z6759 u4 4),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z512,Z4478,Z512,Z512⟩,⟨Z1447,(R Z5441 u22 22),Z1447,Z1447⟩,⟨Z2401,Z7117,Z2401,Z2401⟩,Z3257⟩,⟨⟨(R Z694 u16 16),(R (R Z4765 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1621,(R Z5852 u112 112),Z1621,Z1621⟩,⟨(R u101 Z2729 101),Z7356,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3437⟩,⟨⟨(R u91 Z964 91),(R (R Z4855 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1902 101),Z6252,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u52 Z2876 52),Z7811,(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3754⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4186,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1345,(R Z5177 u112 112),Z1345,Z1345⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z6823 u4 4),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4562 u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1504,(R (R Z5493 u22 22) u112 112),Z1504,Z1504⟩,⟨(R (R Z2458 u16 16) u44 44),Z7160,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3274⟩,⟨⟨(R u80 Z752 80),(R (R Z4788 u8 8) u72 72),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u80 Z1651 80),(R Z5966 u4 4),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2790,Z7644,Z2790,Z2790⟩,Z3550⟩,⟨⟨(R u82 Z1029 82),(R (R Z4882 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z2032 u38 38),Z6492,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R Z2908 u116 116),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1183,Z4911,Z1183,Z1183⟩,⟨Z2117,Z6620,Z2117,Z2117⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z434 65),(R Z4322 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1385 91),(R Z5324 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2332,(R Z6860 u4 4),Z2332,Z2332⟩,Z3193⟩,⟨⟨(R Z640 u5 5),(R Z4671 u112 112),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1545,(R Z5710 u112 112),Z1545,Z1545⟩,⟨(R Z2642 u116 116),Z7251,(R Z2642 u116 116),(R Z2642 u116 116)⟩,(R Z3311 u112 112)⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R (R Z4810 u8 8) u22 22) u72 72),(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨(R u99 Z1811 99),(R Z6026 u4 4),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2831,Z7692,Z2831,Z2831⟩,Z3632⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z4026 u8 8) u72 72),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5090 u22 22),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u108 Z2158 108),(R Z6740 u4 4),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z492,Z4422,Z492,Z492⟩,⟨(R u27 Z1404 27),(R Z5401 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2377 u112 112),Z7048,(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3209⟩,⟨⟨Z670,(R (R Z4752 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1584 91),Z5779,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2663 52),Z7292,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3376⟩,⟨⟨(R u82 Z926 82),(R (R Z4838 u8 8) u72 72),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u108 Z1859 108),Z6194,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2863,Z7747,Z2863,Z2863⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4126,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1253 u72 72),Z5144,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2251 108),(R Z6767 u4 4),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3052⟩,⟨⟨(R u27 Z531 27),Z4510,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1476,(R Z5460 u22 22),Z1476,Z1476⟩,⟨Z2420,Z7125,Z2420,Z2420⟩,Z3262⟩,⟨⟨Z703,(R (R (R Z4769 u8 8) u22 22) u72 72),Z703,Z703⟩,⟨(R Z1632 u16 16),Z5860,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u101 Z2740 101),Z7361,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3446⟩,⟨⟨(R u91 Z973 91),(R (R Z4860 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1933 101),Z6264,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2887,Z7835,Z2887,Z2887⟩,Z3759⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z4214,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u82 Z1351 82),Z5184,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2276,(R Z6828 u4 4),Z2276,Z2276⟩,(R u121 Z3149 121)⟩,⟨⟨Z593,(R Z4594 u112 112),Z593,Z593⟩,⟨Z1512,(R Z5502 u22 22),Z1512,Z1512⟩,⟨(R u121 Z2519 121),Z7177,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3278⟩,⟨⟨(R u80 Z757 80),(R (R Z4793 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1712,(R Z5986 u4 4),Z1712,Z1712⟩,⟨Z2794,Z7650,Z2794,Z2794⟩,Z3569⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R (R Z4886 u8 8) u72 72) u112 112),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6529,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 Z2915 57),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3978 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1195 u85 85),Z4981,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2139 u44 44),Z6662,(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z447 65),(R Z4350 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1390 91),Z5330,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,(R Z6871 u4 4),Z2342,Z2342⟩,Z3197⟩,⟨⟨Z647,Z4711,Z647,Z647⟩,⟨Z1549,(R Z5736 u112 112),Z1549,Z1549⟩,⟨(R u52 Z2651 52),Z7256,(R u52 Z2651 52),(R u52 Z2651 52)⟩,(R Z3315 u112 112)⟩,⟨⟨(R u82 Z910 82),(R (R Z4815 u8 8) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6122,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨Z2841,Z7718,Z2841,Z2841⟩,Z3639⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4046 u8 8) u72 72),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1232,(R Z5098 u22 22),Z1232,Z1232⟩,⟨Z2163,(R Z6746 u4 4),Z2163,Z2163⟩,(R u121 Z2980 121)⟩,⟨⟨Z501,(R Z4442 u112 112),Z501,Z501⟩,⟨(R u91 Z1424 91),Z5405,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2381 u112 112),Z7057,(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3234⟩,⟨⟨Z678,(R (R Z4757 u8 8) u72 72),Z678,Z678⟩,⟨(R u91 Z1591 91),(R Z5819 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2667 52),Z7337,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3384⟩,⟨⟨(R u82 Z930 82),(R (R Z4845 u8 8) u72 72),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u37 Z1882 37),Z6222,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2867,Z7760,Z2867,Z2867⟩,Z3716⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4146,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5153,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2258 108),(R Z6773 u4 4),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u91 Z550 91),(R Z4526 u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1494 u85 85),(R Z5467 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2430 u103 103) u112 112),Z7132,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3266⟩,⟨⟨(R u80 Z710 80),(R (R (R Z4777 u8 8) u72 72) u112 112),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u80 Z1642 80),Z5869,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7376,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3462⟩,⟨⟨(R u91 Z982 91),(R (R Z4866 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1939 101),Z6282,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2894,Z7842,Z2894,Z2894⟩,Z3810⟩⟩,⟨⟨⟨Z300,Z4242,Z300,Z300⟩,⟨(R u27 Z1363 27),Z5190,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2291 37),(R Z6834 u4 4),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3172⟩,⟨⟨(R u80 Z603 80),(R Z4622 u112 112),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R Z1524 u22 22),(R Z5507 u22 22),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2541,Z7187,Z2541,Z2541⟩,Z3282⟩,⟨⟨Z761,(R (R Z4797 u8 8) u72 72),Z761,Z761⟩,⟨(R Z1737 u38 38),(R Z5998 u4 4),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2798,Z7664,Z2798,Z2798⟩,Z3589⟩,⟨⟨(R u82 Z1134 82),(R (R Z4890 u8 8) u72 72),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R Z2060 u72 72) u103 103),Z6546,(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,(R u121 Z2930 121),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3991 u8 8) u22 22) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1199,Z5072,Z1199,Z1199⟩,⟨(R u108 Z2147 108),Z6688,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z471,(R Z4362 u22 22),Z471,Z471⟩,⟨Z1394,Z5337,Z1394,Z1394⟩,⟨(R Z2351 u38 38),(R Z6876 u4 4),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3201⟩,⟨⟨Z654,Z4726,Z654,Z654⟩,⟨Z1553,Z5749,Z1553,Z1553⟩,⟨(R u52 Z2655 52),Z7270,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3331⟩,⟨⟨(R u82 Z916 82),(R (R Z4825 u8 8) u72 72),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u99 Z1845 99),Z6146,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2855 u103 103),Z7725,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3661⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4086,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1240,Z5116,Z1240,Z1240⟩,⟨(R (R Z2195 u35 35) u44 44),(R Z6753 u4 4),(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z508,Z4458,Z508,Z508⟩,⟨(R u91 Z1428 91),Z5415,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2389,Z7110,Z2389,Z2389⟩,Z3246⟩,⟨⟨(R u6 Z688 6),(R (R (R Z4761 u8 8) u72 72) u112 112),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u91 Z1598 91),(R Z5848 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2712 37),Z7347,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3417⟩,⟨⟨(R u82 Z934 82),(R (R Z4849 u8 8) u72 72),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u101 Z1891 101),Z6230,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u52 Z2872 52),Z7805,(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3747⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4162 u112 112),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1329 u18 18),Z5171,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2265 108),(R Z6778 u4 4),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z558 91),Z4542,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1499 u85 85),(R (R Z5488 u22 22) u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2438,Z7147,Z2438,Z2438⟩,Z3270⟩,⟨⟨Z724,(R (R (R Z4784 u8 8) u22 22) u72 72),Z724,Z724⟩,⟨(R u80 Z1646 80),(R Z5958 u4 4),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2780,Z7637,Z2780,Z2780⟩,Z3524⟩,⟨⟨(R u82 Z1016 82),(R (R Z4874 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 Z1972 37),Z6464,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2901,Z3816⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4262,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1377 27),(R Z5214 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),(R Z6840 u4 4),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3180⟩,⟨⟨(R u108 Z607 108),Z4646,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1530,Z5604,Z1530,Z1530⟩,⟨(R u82 Z2585 82),Z7235,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3291⟩,⟨⟨(R u80 Z806 80),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1759 u97 97),(R Z6010 u4 4),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2802,Z7675,Z2802,Z2802⟩,Z3602⟩,⟨⟨Z1148,(R (R Z4895 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u57 Z2070 57),Z6560,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2934 121),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1180,(R (R Z4902 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u121 Z2106 121),Z6617,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z352 u103 103),Z4306,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1382 91),(R Z5294 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),(R Z6847 u4 4),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3187⟩,⟨⟨Z621,(R Z4662 u112 112),Z621,Z621⟩,⟨Z1540,Z5677,Z1540,Z1540⟩,⟨(R u99 Z2632 99),Z7245,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3301⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R (R (R (R Z4806 u8 8) u22 22) u72 72) u112 112),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u99 Z1799 99),(R Z6020 u4 4),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2827,Z7681,Z2827,Z2827⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4006 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1210,Z5084,Z1210,Z1210⟩,⟨(R u108 Z2155 108),(R Z6736 u4 4),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z484,Z4386,Z484,Z484⟩,⟨(R u27 Z1400 27),Z5377,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2372,Z7042,Z2372,Z2372⟩,Z3206⟩,⟨⟨Z666,(R (R Z4747 u8 8) u72 72),Z666,Z666⟩,⟨(R u27 Z1565 27),(R Z5772 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2660 52),Z7285,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3372⟩,⟨⟨(R u82 Z923 82),(R (R Z4834 u8 8) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6168,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u52 Z2860 52),Z7743,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4114,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1250 u72 72),Z5127,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 (R u99 Z2205 99) 108),(R Z6761 u4 4),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u27 Z518 27),Z4482,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1455 21),(R Z5443 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2403,Z7118,Z2403,Z2403⟩,Z3258⟩,⟨⟨(R u80 Z698 80),(R (R Z4766 u8 8) u72 72),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R Z1627 u16 16),Z5853,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u101 Z2732 101),Z7357,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3439⟩,⟨⟨(R u91 Z967 91),(R (R Z4856 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1903 101),Z6254,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u52 Z2877 52),Z7815,(R u52 Z2877 52),(R u52 Z2877 52)⟩,Z3756⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4190,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u82 Z1347 82),Z5179,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u108 Z2273 108),(R Z6824 u4 4),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z4574,(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨Z1506,(R Z5494 u22 22),Z1506,Z1506⟩,⟨(R (R Z2460 u16 16) u44 44),Z7164,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3275⟩,⟨⟨(R u80 Z753 80),(R (R Z4789 u8 8) u72 72),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u80 Z1652 80),(R Z5968 u4 4),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2791,Z7646,Z2791,Z2791⟩,Z3563⟩,⟨⟨(R Z1040 u116 116),(R (R (R Z4883 u8 8) u72 72) u112 112),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6494,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z2909,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1184,Z4917,Z1184,Z1184⟩,⟨Z2124,Z6622,Z2124,Z2124⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z437 65),(R Z4326 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1387 91),Z5327,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2336,(R Z6861 u4 4),Z2336,Z2336⟩,Z3194⟩,⟨⟨(R Z642 u5 5),Z4686,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1546,(R Z5732 u112 112),Z1546,Z1546⟩,⟨(R u52 Z2648 52),Z7252,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3312⟩,⟨⟨Z830,(R (R (R Z4811 u8 8) u22 22) u72 72),Z830,Z830⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R Z6028 u4 4),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨Z2834,Z7694,Z2834,Z2834⟩,Z3633⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z4034 u8 8) u72 72),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5091 u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u108 Z2159 108),(R Z6742 u4 4),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z497,Z4426,Z497,Z497⟩,⟨(R u91 Z1421 91),(R Z5402 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2378 u112 112),Z7050,(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3210⟩,⟨⟨Z671,(R (R (R Z4753 u8 8) u22 22) u72 72),Z671,Z671⟩,⟨(R u91 Z1585 91),Z5780,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2664 52),Z7332,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3378⟩,⟨⟨(R u82 Z927 82),(R (R Z4839 u8 8) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u108 Z1862 108),Z6196,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u52 Z2864 52),Z7754,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4130 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5145,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2252 108),(R Z6768 u4 4),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u91 Z541 91),Z4514,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1477,(R Z5461 u22 22),Z1477,Z1477⟩,⟨Z2424,Z7127,Z2424,Z2424⟩,Z3263⟩,⟨⟨Z704,(R (R Z4772 u8 8) u72 72),Z704,Z704⟩,⟨Z1634,Z5861,Z1634,Z1634⟩,⟨Z2753,Z7371,Z2753,Z2753⟩,Z3447⟩,⟨⟨(R u91 Z977 91),(R (R (R Z4861 u8 8) u72 72) u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1934 101),Z6270,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2888,Z7836,Z2888,Z2888⟩,Z3762⟩⟩,⟨⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R Z4226 u112 112),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨Z1352,Z5187,Z1352,Z1352⟩,⟨(R u37 Z2278 37),(R Z6829 u4 4),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u80 Z596 80),Z4606,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1513,(R Z5504 u22 22),Z1513,Z1513⟩,⟨(R u121 Z2525 121),Z7178,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3279⟩,⟨⟨(R u80 Z758 80),(R (R Z4794 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1726,(R Z5988 u4 4),Z1726,Z1726⟩,⟨Z2795,Z7651,Z2795,Z2795⟩,Z3570⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R (R Z4887 u8 8) u72 72) u112 112),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2049,Z6531,Z2049,Z2049⟩,(R u57 Z2917 57),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3982 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1196 u85 85),(R Z5038 u112 112),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2143 u44 44),Z6670,(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z450 65),(R Z4354 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1391 91),Z5331,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,(R Z6872 u4 4),Z2345,Z2345⟩,Z3198⟩,⟨⟨Z648,Z4714,Z648,Z648⟩,⟨Z1550,(R Z5737 u112 112),Z1550,Z1550⟩,⟨(R u52 Z2652 52),Z7266,(R u52 Z2652 52),(R u52 Z2652 52)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u82 Z911 82),(R (R (R Z4819 u8 8) u72 72) u112 112),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1818,Z6126,Z1818,Z1818⟩,⟨Z2845,Z7720,Z2845,Z2845⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4070,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1234,(R Z5099 u22 22),Z1234,Z1234⟩,⟨Z2168,(R Z6747 u4 4),Z2168,Z2168⟩,(R u121 Z2981 121)⟩,⟨⟨Z504,Z4446,Z504,Z504⟩,⟨(R u91 Z1425 91),Z5408,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,Z7065,Z2382,Z2382⟩,Z3239⟩,⟨⟨(R u6 Z679 6),(R (R Z4758 u8 8) u72 72),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u91 Z1592 91),(R Z5840 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2700,Z7340,Z2700,Z2700⟩,Z3388⟩,⟨⟨(R u82 Z931 82),(R (R Z4846 u8 8) u72 72),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u37 Z1883 37),Z6224,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2869,Z7762,Z2869,Z2869⟩,Z3719⟩⟩,⟨⟨⟨Z175,Z4147,Z175,Z175⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5154,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2259 108),(R Z6774 u4 4),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3105⟩,⟨⟨(R u91 Z554 91),Z4530,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1495 u85 85),(R Z5469 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2432 u103 103) u112 112),Z7134,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3267⟩,⟨⟨(R u80 Z713 80),(R (R Z4781 u8 8) u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1643,Z5870,Z1643,Z1643⟩,⟨(R (R Z2777 u22 22) u38 38),Z7383,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3463⟩,⟨⟨Z985,(R (R Z4867 u8 8) u72 72),Z985,Z985⟩,⟨(R u37 Z1960 37),Z6286,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2895,Z7847,Z2895,Z2895⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z4246,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1365 27),Z5191,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2304 101),(R Z6836 u4 4),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3173⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4630,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R Z1525 u22 22),(R Z5508 u22 22),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u52 Z2553 52),Z7228,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3283⟩,⟨⟨Z764,(R (R Z4798 u8 8) u72 72),Z764,Z764⟩,⟨Z1751,(R Z6000 u4 4),Z1751,Z1751⟩,⟨Z2799,Z7665,Z2799,Z2799⟩,Z3591⟩,⟨⟨Z1136,(R (R Z4891 u8 8) u72 72),Z1136,Z1136⟩,⟨(R (R (R Z2061 u72 72) u103 103) u112 112),Z6548,(R (R (R Z2061 u72 72) u103 103) u112 112),(R (R (R Z2061 u72 72) u103 103) u112 112)⟩,(R u121 Z2931 121),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3994 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1200 u85 85),(R Z5073 u22 22),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2148,Z6706,Z2148,Z2148⟩,(R u57 Z2953 57)⟩,⟨⟨Z472,(R Z4366 u22 22),Z472,Z472⟩,⟨(R u27 Z1395 27),Z5338,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2353 u38 38),(R Z6877 u4 4),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3202⟩,⟨⟨Z656,Z4730,Z656,Z656⟩,⟨(R u27 Z1554 27),Z5750,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2656 52),Z7271,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3333⟩,⟨⟨(R u82 Z918 82),(R (R Z4826 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6150,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R Z2856 u103 103),Z7726,(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3663⟩⟩,⟨⟨⟨Z88,Z4090,Z88,Z88⟩,⟨Z1242,Z5117,Z1242,Z1242⟩,⟨(R u108 Z2197 108),(R Z6754 u4 4),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z509,Z4462,Z509,Z509⟩,⟨(R u91 Z1429 91),Z5417,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2391,Z7112,Z2391,Z2391⟩,Z3247⟩,⟨⟨(R u6 Z689 6),(R (R Z4762 u8 8) u72 72),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1603,(R Z5849 u112 112),Z1603,Z1603⟩,⟨(R u37 Z2714 37),Z7348,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3432⟩,⟨⟨(R u82 Z935 82),(R (R (R Z4852 u8 8) u72 72) u112 112),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u101 Z1892 101),Z6232,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2873,Z7807,Z2873,Z2873⟩,Z3749⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4174,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1330,(R Z5174 u112 112),Z1330,Z1330⟩,⟨(R u108 Z2269 108),(R Z6818 u4 4),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z560,Z4546,Z560,Z560⟩,⟨Z1500,(R (R Z5489 u22 22) u112 112),Z1500,Z1500⟩,⟨Z2443,Z7149,Z2443,Z2443⟩,Z3271⟩,⟨⟨Z739,(R (R Z4785 u8 8) u72 72),Z739,Z739⟩,⟨Z1647,(R Z5960 u4 4),Z1647,Z1647⟩,⟨Z2781,Z7638,Z2781,Z2781⟩,Z3525⟩,⟨⟨(R u82 Z1018 82),(R (R (R Z4876 u8 8) u72 72) u112 112),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 Z1973 37),Z6476,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2905,Z3817⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4266,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1378 91),(R (R Z5215 u22 22) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),(R Z6842 u4 4),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3181⟩,⟨⟨(R u80 Z608 80),(R Z4650 u112 112),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1533,(R Z5634 u112 112),Z1533,Z1533⟩,⟨(R u82 Z2586 82),Z7237,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3294⟩,⟨⟨(R u80 Z809 80),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1760 u97 97),(R Z6012 u4 4),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2803,Z7676,Z2803,Z2803⟩,Z3604⟩,⟨⟨(R u21 Z1151 21),(R (R Z4898 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2093 121),Z6568,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2935 121),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29750 ok29750)
