import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s31211 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 57349) (lf 57349)) (node (lf 97318121824421) (lf 1144008873956327454) (lf 97318121824421) (lf 97318121824421)) (node (lf 745551) (lf 1153018270220443696) (lf 745551) (lf 745551)) (node (lf 141303419363505) (lf 9445624768634053771300) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1171595) (lf 102266124656698) (lf 1171595) (lf 1171595)) (node (lf 864788446912544936) (lf 131954818515056) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839151175) (lf 8117261021547782684680) (lf 5839151175) (lf 5839151175)) (lf 9372081034554964132026)) (node (node (lf 50031738740763) (lf 136351119769646) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341787) (lf 9372081028500401651824) (lf 4228341787) (lf 4228341787)) (node (lf 6107619359) (lf 936838887815544844) (lf 6107619359) (lf 6107619359)) (lf 9482770506747171700928)) (node (node (lf 35736342749209) (lf 7084387477402337886232) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 1112477078420455438) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 9445723835731228196878) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522869))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 19998916654) (lf 6641611585233067819048) (lf 19998916654) (lf 19998916654)) (node (lf 1695823) (lf 936857579513495603) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 9445669811227397324848) (lf 2023603) (lf 2023603))) (node (node (lf 927837191354310794) (lf 116558433779736) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825639461) (lf 1008916279371497518) (lf 3825639461) (lf 3825639461)) (node (lf 8120868889) (lf 7305703361494888349704) (lf 8120868889) (lf 8120868889)) (lf 1139548161054572732)) (node (node (lf 1946378253) (lf 15302459492) (lf 1946378253) (lf 1946378253)) (node (lf 68723570860085) (lf 846775145363636232) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510223393) (lf 990900775847247884) (lf 6510223393) (lf 6510223393)) (lf 3260681)) (node (node (lf 123708011454617) (lf 9298122867041077215256) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744817) (lf 1153019920428040206) (lf 141300197744817) (lf 141300197744817)) (node (lf 1117024664420122792) (lf 7674692296060883664922) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3440961))) (node (node (node (lf 2617319431) (lf 10469531676) (lf 2617319431) (lf 2617319431)) (node (lf 7449468967) (lf 8265006128515753967656) (lf 7449468967) (lf 7449468967)) (node (lf 16040714383) (lf 1153035865829670992) (lf 16040714383) (lf 16040714383)) (node (lf 16980549861) (lf 8781641079862801956934) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981059645553131524) (lf 131951865233436) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1515671) (lf 9371954901322555981888) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 8781641045777941495816) (lf 14698569883) (lf 14698569883)) (lf 70927023841377)) (node (node (lf 103914654638235) (lf 138555109113976) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472885) (lf 135799215603724) (lf 139101174472885) (lf 139101174472885)) (node (lf 140752589652176) (lf 9445426598155821203470) (lf 140752589652176) (lf 140752589652176)) (lf 3227925)) (node (node (lf 55528894308389) (lf 8264898035527627112476) (lf 55528894308389) (lf 55528894308389)) (node (lf 680003) (lf 806241101060374560) (lf 680003) (lf 680003)) (node (lf 69826438291503) (lf 8781388857392947822624) (lf 69826438291503) (lf 69826438291503)) (lf 3211601))) (node (node (node (lf 7305658333200028598407) (lf 1080947482781679640) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176731410574) (lf 109963243782196) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1080987069898653896) (lf 5682236760618164142088) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 17249018041)) (node (node (lf 204809) (lf 11678351406) (lf 204809) (lf 204809)) (node (lf 4362543129) (lf 8265105231896812109908) (lf 4362543129) (lf 4362543129)) (node (lf 123709890928797) (lf 846761396367736844) (lf 123709890928797) (lf 123709890928797)) (lf 70926084087873)) (node (node (lf 2080595983) (lf 6641584554839210524696) (lf 2080595983) (lf 2080595983)) (node (lf 8523358271) (lf 108859637678092) (lf 8523358271) (lf 8523358271)) (node (lf 1876195) (lf 7674638246268285353998) (lf 1876195) (lf 1876195)) (lf 3309861)) (node (node (lf 6912598055) (lf 9297996768450533867548) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768159698950) (lf 891811143516471332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974385) (lf 8117504229121800667168) (lf 1974385) (lf 1974385)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3457393) (lf 155655) (lf 155655)) (node (lf 11342766217) (lf 8486466131094915432478) (lf 11342766217) (lf 11342766217)) (node (lf 1794253) (lf 891816092325429308) (lf 1794253) (lf 1794253)) (node (lf 16174948529) (lf 8781641061171104284708) (lf 16174948529) (lf 16174948529))) (node (node (lf 17985404941) (lf 131954818023491) (lf 17985404941) (lf 17985404941)) (node (lf 1080969475564880040) (lf 1008922876307046484) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 135254360342726) (lf 6493974564656153624584) (lf 135254360342726) (lf 135254360342726)) (lf 8658067517)) (node (node (lf 10404369013426501156891) (lf 13423247412) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 138001528627387) (lf 108863664611398) (lf 138001528627387) (lf 138001528627387)) (node (lf 12913153246644708950046) (lf 846773490995822604) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 9482761497348356702400)) (node (node (lf 87046201075363972919820312) (lf 9371810764144247308312) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 70922862567473) (lf 846775145766289422) (lf 70922862567473) (lf 70922862567473)) (node (lf 16712081639) (lf 7305631313796454940698) (lf 16712081639) (lf 16712081639)) (lf 3473719))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 103365905588388) (lf 6862999535715749363752) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436465167) (lf 990900775847247923) (lf 5436465167) (lf 5436465167)) (node (lf 1859763) (lf 7674737350748855124028) (lf 1859763) (lf 1859763))) (node (node (lf 221203) (lf 131951596797976) (lf 221203) (lf 221203)) (node (lf 134702859460773) (lf 7822284277342989189172) (lf 134702859460773) (lf 134702859460773)) (node (lf 1549304248956256280) (lf 9445525674049088651272) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 115457138711704186634747966)) (node (node (lf 51129237069837) (lf 16913072252) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311901) (lf 1112497968739041288) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321697) (lf 1071971067906097164) (lf 6510321697) (lf 6510321697)) (lf 3244301)) (node (node (lf 1008911880453079196) (lf 9298167903037351002136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197728433) (lf 806241100657721370) (lf 141300197728433) (lf 141300197728433)) (node (lf 1117024664285675688) (lf 7674737332057157451802) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3211591))) (node (node (node (lf 4764852231) (lf 12885450816) (lf 4764852231) (lf 4764852231)) (node (lf 61027123585039) (lf 963880282695057448) (lf 61027123585039) (lf 61027123585039)) (node (lf 184725470322766) (lf 1153057310265835630) (lf 184725470322766) (lf 184725470322766)) (node (lf 16443416757) (lf 9445723872015111913552) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893331) (lf 95668115193886) (lf 10268893331) (lf 10268893331)) (node (lf 1466519) (lf 9298276011418640646208) (lf 1466519) (lf 1466519)) (node (lf 68725718605853) (lf 720654007852449804) (lf 68725718605853) (lf 68725718605853)) (lf 70927023808577)) (node (node (lf 103364831715482) (lf 7084252369413516525592) (lf 103364831715482) (lf 103364831715482)) (node (lf 139100905971885) (lf 135800423710732) (lf 139100905971885) (lf 139100905971885)) (node (lf 140752589553824) (lf 7674566188674247294990) (lf 140752589553824) (lf 140752589553824)) (lf 3162395)) (node (node (lf 125905424130211) (lf 837764099160358940) (lf 125905424130211) (lf 125905424130211)) (node (lf 15369674953) (lf 936847139521822752) (lf 15369674953) (lf 15369674953)) (node (lf 132507192090855) (lf 8117360113933724549152) (lf 132507192090855) (lf 132507192090855)) (lf 3342673))) (node (node (node (lf 1188963496369373188) (lf 94568469520412) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416622121) (lf 1135006073687605300) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 6936615357632695353352) (lf 14295916691) (lf 14295916691)) (lf 8389615675)) (node (node (lf 101715631349897) (lf 14362706006) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526453) (lf 8855446079352376918102) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344076) (lf 1071941381091704844) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304358969585)) (node (node (lf 105014166282395) (lf 864785696656195608) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341871) (lf 120952453488652) (lf 8523341871) (lf 8523341871)) (node (lf 1876133) (lf 7305757407988951777294) (lf 1876133) (lf 1876133)) (lf 3195179)) (node (node (lf 15503532199) (lf 1080973872201596956) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575462789254) (lf 1112503468176310308) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 70926084202577) (lf 9445723845626832846880) (lf 70926084202577) (lf 70926084202577)) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 101716168319113) (lf 783720904437121064) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925327) (lf 936852084572684348) (lf 1925327) (lf 1925327)) (node (lf 2023669) (lf 8117414165925346115632) (lf 2023669) (lf 2023669))) (node (node (lf 1216014782356905990) (lf 85772107743256) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 483379) (lf 1144031964640034902) (lf 483379) (lf 483379)) (node (lf 6510272597) (lf 8781370829800298774536) (lf 6510272597) (lf 6510272597)) (lf 141304224768221)) (node (node (lf 8043492070650799079562) (lf 123158187999296) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126004373065261234) (lf 135798812934152) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 794717) (lf 1071953475719790604) (lf 794717) (lf 794717)) (lf 3293443)) (node (node (lf 88521357631641) (lf 1117002668952191000) (lf 88521357631641) (lf 88521357631641)) (node (lf 96718788228421268288241712) (lf 1112497969141694478) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16175112393) (lf 7674584209669826576410) (lf 16175112393) (lf 16175112393)) (lf 3522875))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 103365905588388) (lf 9297969753449839362088) (lf 103365905588388) (lf 103365905588388)) (node (lf 909391) (lf 1153030368271532102) (lf 909391) (lf 909391)) (node (lf 8121131061) (lf 8117504244514963456060) (lf 8121131061) (lf 8121131061))) (node (node (lf 3557007385) (lf 86871887822876) (lf 3557007385) (lf 3557007385)) (node (lf 1098979476296319140) (lf 963880284305670208) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8255152219) (lf 9445579717244617195528) (lf 8255152219) (lf 8255152219)) (lf 1153061709118619886)) (node (node (lf 6241394717) (lf 139652339056726) (lf 6241394717) (lf 6241394717)) (node (lf 11658900736126696718364) (lf 1112503466297262088) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8657838161) (lf 1153052355081388044) (lf 8657838161) (lf 8657838161)) (lf 3162383)) (node (node (lf 303139) (lf 774706007795548188) (lf 303139) (lf 303139)) (node (lf 141300197695649) (lf 936833390257528858) (lf 141300197695649) (lf 141300197695649)) (node (lf 8389533797) (lf 8781587012478017601562) (lf 8389533797) (lf 8389533797)) (lf 3342663))) (node (node (node (lf 10134560903) (lf 14362435670) (lf 10134560903) (lf 10134560903)) (node (lf 105015240155279) (lf 9298167911833444024360) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085573321) (lf 738665108095467528) (lf 123709085573321) (lf 123709085573321)) (lf 974935)) (node (node (lf 14429642899) (lf 139648580960286) (lf 14429642899) (lf 14429642899)) (node (lf 1368215) (lf 1080981571735781462) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669852) (lf 891790796242665484) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889590897)) (node (node (lf 1302559) (lf 8855139800492854706200) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697948) (lf 135800692178956) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772459235) (lf 6493992582353198022670) (lf 15772459235) (lf 15772459235)) (lf 3326235)) (node (node (lf 6641602578041397330052) (lf 1135001674567352348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 116561924391044) (lf 990890335050367008) (lf 116561924391044) (lf 116561924391044)) (node (lf 131407143362735) (lf 7674692299359418548256) (lf 131407143362735) (lf 131407143362735)) (lf 3195229))) (node (node (node (lf 92919001325703) (lf 954849991749959710) (lf 92919001325703) (lf 92919001325703)) (node (lf 11216124835161333678120) (lf 109964049088576) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 981902380739747986) (lf 8781289765007005958152) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980599019)) (node (node (lf 101165338640520) (lf 16644407416) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526425) (lf 9298194964217533874272) (lf 12953526425) (lf 12953526425)) (node (lf 9298154428528259072156) (lf 891800691847462924) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224751809)) (node (node (lf 105014032031887) (lf 1080958478770372632) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 130849266098188) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012121219110) (lf 7674737325460087685134) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359023)) (node (node (lf 8486285992611741450374) (lf 9371909845535072895004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 846775148047990832) (lf 13490512009) (lf 13490512009)) (node (lf 8657969201) (lf 8117360116132747804708) (lf 8657969201) (lf 8657969201)) (lf 3260781)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 11879653513) (lf 109962706878504) (lf 11879653513) (lf 11879653513)) (node (lf 1053962173398220938) (lf 1071960077420576828) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 2007219) (lf 8781541988576371720240) (lf 2007219) (lf 2007219))) (node (node (lf 96217938911367) (lf 98966247473176) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466531) (lf 1135043457082949752) (lf 1466531) (lf 1466531)) (node (lf 6510272537) (lf 7674584199774221926408) (lf 6510272537) (lf 6510272537)) (lf 139104664395965)) (node (node (lf 1286173) (lf 139650862661696) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 806232303356608520) (lf 35738222026805) (lf 35738222026805)) (node (lf 794705) (lf 990895278289027084) (lf 794705) (lf 794705)) (lf 3383707)) (node (node (lf 123705863954585) (lf 8265105198911463276568) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228420168508112928) (lf 1112503466699915278) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15369576617) (lf 7674638252865355120666) (lf 15369576617) (lf 15369576617)) (lf 3326269))) (node (node (node (lf 1351813) (lf 3277185) (lf 1351813) (lf 1351813)) (node (lf 3288719375) (lf 9297996775047603634216) (lf 3288719375) (lf 3288719375)) (node (lf 16040730831) (lf 990906275217506384) (lf 16040730831) (lf 16040730831)) (node (lf 16980582645) (lf 9445804925813288452156) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182836931263069306884) (lf 105563585773596) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 93696104730989123072213014) (lf 9371909865326282195008) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6107586587) (lf 9445624753240890982408) (lf 6107586587) (lf 6107586587)) (lf 1148555360443678910)) (node (node (lf 4093878285) (lf 139653010145376) (lf 4093878285) (lf 4093878285)) (node (lf 103916399665325) (lf 1153019920025387016) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345474257) (lf 7305604285601620901902) (lf 141302345474257) (lf 141302345474257)) (lf 3293455)) (node (node (lf 1017911383462019235) (lf 774711505353768988) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9445602264933595480224) (lf 990890334647713818) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 24428642404) (lf 6493992592248802672672) (lf 24428642404) (lf 24428642404)) (lf 3260747))) (node (node (node (lf 11208351879) (lf 16107044931) (lf 11208351879) (lf 11208351879)) (node (lf 131404458745999) (lf 109962841129006) (lf 131404458745999) (lf 131404458745999)) (node (lf 1008921229322191048) (lf 936823494652559368) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2023639)) (node (node (lf 1677910025) (lf 105564391079976) (lf 1677910025) (lf 1677910025)) (node (lf 4362543157) (lf 1117015866312949856) (lf 4362543157) (lf 4362543157)) (node (lf 123709890978005) (lf 1152999578522468364) (lf 123709890978005) (lf 123709890978005)) (lf 70926889394241)) (node (node (lf 2214846487) (lf 900806797093486616) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 135801497583628) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 8781388847497343172622) (lf 1876069) (lf 1876069)) (lf 3277089)) (node (node (lf 8412526040113556504708) (lf 6862999529118679597084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1153019921635999776) (lf 1630279) (lf 1630279)) (node (lf 8855513644349823500462) (lf 7674737335355692335136) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342685))) (node (node (node (lf 900812293645844612) (lf 837761894164414504) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132503030849709) (lf 1144019870012129344) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832804051) (lf 6493947543058389352456) (lf 14832804051) (lf 14832804051)) (lf 17114816731)) (node (node (lf 32437673631771) (lf 105564793733166) (lf 32437673631771) (lf 32437673631771)) (node (lf 9150449853405299277976) (lf 9298276029010826690656) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8523620439) (lf 1153009474127265804) (lf 8523620439) (lf 8523620439)) (lf 141303956250849)) (node (node (lf 855771900802187406) (lf 8264925054926368129048) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 17114325179) (lf 140754065293324) (lf 17114325179) (lf 17114325179)) (node (lf 16040911047) (lf 8117504219226196017166) (lf 16040911047) (lf 16040911047)) (lf 3244337)) (node (node (lf 31338833158153) (lf 9372026939125384740892) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712329) (lf 936847140595564592) (lf 1712329) (lf 1712329)) (node (lf 17248952559) (lf 9445579732637779984420) (lf 17248952559) (lf 17248952559)) (lf 3211631))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (node (lf 11342766245) (lf 963880282023968798) (lf 11342766245) (lf 11342766245)) (node (lf 745539) (lf 1153019922709741616) (lf 745539) (lf 745539)) (node (lf 132507191877809) (lf 8117504231320823922724) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269899) (lf 123156846174304) (lf 1269899) (lf 1269899)) (node (lf 8855301943827497320616) (lf 136352865026168) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 712775) (lf 8781343808202534502408) (lf 712775) (lf 712775)) (lf 2072701)) (node (node (lf 50031738707987) (lf 138550143057966) (lf 50031738707987) (lf 50031738707987)) (node (lf 8254873627) (lf 12013461516) (lf 8254873627) (lf 8254873627)) (node (lf 8523571231) (lf 990882084149297164) (lf 8523571231) (lf 8523571231)) (lf 9482770506747171569856)) (node (node (lf 53330676293663) (lf 8855274908481676066840) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356162593) (lf 806234502782550030) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175128805) (lf 9445804900524521013262) (lf 16175128805) (lf 16175128805)) (lf 3359031))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 19998916642) (lf 6862972514117985091624) (lf 19998916642) (lf 19998916642)) (node (lf 5436465223) (lf 936857586157355078) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 8781641067768174051376) (lf 2056403) (lf 2056403))) (node (node (lf 7600842271574514024582) (lf 117657945423896) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4094074917) (lf 8265105211006091182126) (lf 4094074917) (lf 4094074917)) (node (lf 8120967193) (lf 7674638242969750470664) (lf 8120967193) (lf 8120967193)) (lf 1153060609204125884)) (node (node (lf 4093878299) (lf 15436677222) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860061) (lf 891787497708085256) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838113) (lf 1071965570347876364) (lf 8657838113) (lf 8657838113)) (lf 3326217)) (node (node (lf 864779649745649816) (lf 9371909843336049639448) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744801) (lf 806232304564568090) (lf 141300197744801) (lf 141300197744801)) (node (lf 1080990369708572840) (lf 8117414153830718210074) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 10604339230) (lf 4764803079) (lf 4764803079)) (node (lf 7449600047) (lf 9150449844055423057960) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1071977669606621276) (lf 1712209) (lf 1712209)) (node (lf 16980549845) (lf 9445723866517553774662) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182981059645553180676) (lf 138548935098396) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 2023609) (lf 9150666030031676768320) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 9445723832432693313544) (lf 16846119067) (lf 16846119067)) (lf 70927023841345)) (node (node (lf 121506840682651) (lf 139654620758136) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557073053) (lf 98416625664012) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709823778976) (lf 6051252710184853962766) (lf 123709823778976) (lf 123709823778976)) (lf 3277077)) (node (node (lf 10773132748219717271556) (lf 9150341751067296202780) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 811075) (lf 891811143248035872) (lf 811075) (lf 811075)) (node (lf 13503584177088541540430) (lf 6936768493214165762080) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3244369))) (node (node (node (lf 1122313) (lf 1080947480969371672) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715618958) (lf 963869287847215156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 5903597689503081414664) (lf 6107619411) (lf 6107619411)) (lf 1153058410315284664)) (node (node (lf 2214797321) (lf 12081004596) (lf 2214797321) (lf 2214797321)) (node (lf 8120705081) (lf 9150548947436481200212) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218701) (lf 891797393312530444) (lf 139103322218701) (lf 139103322218701)) (lf 116061638510497148659695712)) (node (node (lf 4228112399) (lf 6862945483724127797272) (lf 4228112399) (lf 4228112399)) (node (lf 4228341807) (lf 135802974158860) (lf 4228341807) (lf 4228341807)) (node (lf 15369789605) (lf 8117360104038119899150) (lf 15369789605) (lf 15369789605)) (lf 3375401)) (node (node (lf 11342766243) (lf 7822284264148849655836) (lf 11342766243) (lf 11342766243)) (node (lf 1035945575865450695) (lf 936838887815667748) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8657969263) (lf 8781587015776552484896) (lf 8657969263) (lf 8657969263)) (lf 3342687)))) (node (node (node (node (lf 286727) (lf 3482023) (lf 286727) (lf 286727)) (node (lf 101716705222821) (lf 8855401012569777553438) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925325) (lf 1112497972228702268) (lf 1925325) (lf 1925325)) (node (lf 141303419117745) (lf 9445804912619148918820) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 147336437276676) (lf 1080987063388209219) (lf 147336437276676) (lf 147336437276676)) (node (lf 1080969475564863656) (lf 1117009267364134996) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 135254360342678) (lf 7305631303900850290696) (lf 135254360342678) (lf 135254360342678)) (lf 8389566557)) (node (node (lf 10404369013426366930962) (lf 123157382692916) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 138001394393243) (lf 74770213339144) (lf 138001394393243) (lf 138001394393243)) (node (lf 12913288357932333383710) (lf 891809487940616204) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3162371)) (node (node (lf 10625756967207516225564) (lf 963880281621315608) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862567457) (lf 891790796242968590) (lf 70922862567457) (lf 70922862567457)) (node (lf 16175128745) (lf 7674566195271317061658) (lf 16175128745) (lf 16175128745)) (lf 3359035))) (node (node (node (lf 73733) (lf 3441021) (lf 73733) (lf 73733)) (node (lf 11812577444) (lf 7084360464600666636328) (lf 11812577444) (lf 11812577444)) (node (lf 647239) (lf 990900777659367494) (lf 647239) (lf 647239)) (node (lf 1728691) (lf 8117459208518689669180) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 136349643374616) (lf 10403111059) (lf 10403111059)) (node (lf 846777897163571364) (lf 1008916279774150708) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1794139) (lf 7305757404690416893960) (lf 1794139) (lf 1794139)) (lf 141304358985967)) (node (node (lf 51131384569883) (lf 17047289982) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810909) (lf 936823494652878856) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010313297) (lf 1153035862406725644) (lf 70925010313297) (lf 70925010313297)) (lf 3260685)) (node (node (lf 1008911880453079192) (lf 9371954879332323426328) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728417) (lf 1112485875318915098) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040943843) (lf 8117459189826991996954) (lf 16040943843) (lf 16040943843)) (lf 3227975))) (node (node (node (lf 4764917767) (lf 1638539) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122137102) (lf 1117002670025932840) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513271053890756686) (lf 639585914816921608) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 991351) (lf 9445804936808404729936) (lf 991351) (lf 991351))) (node (node (lf 10671562903) (lf 102265185058846) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 9372062987713613070400) (lf 1564839) (lf 1564839)) (node (lf 68725987057749) (lf 738668406630367244) (lf 68725987057749) (lf 68725987057749)) (lf 70927023743073)) (node (node (lf 120957017759898) (lf 7822122132363240767512) (lf 120957017759898) (lf 120957017759898)) (node (lf 139100905906333) (lf 90163376324620) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214430625952) (lf 8117288046444081840142) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3195163)) (node (node (lf 125905692598437) (lf 864785696924631068) (lf 125905692598437) (lf 125905692598437)) (node (lf 14295834757) (lf 936836691409895456) (lf 14295834757) (lf 14295834757)) (node (lf 132507192058031) (lf 8781442900588476366880) (lf 132507192058031) (lf 132507192058031)) (lf 3227993))) (node (node (node (lf 1188972292462395396) (lf 864776894858919964) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 62125695688745) (lf 864793394579767354) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698602707) (lf 7305550239107557474312) (lf 14698602707) (lf 14698602707)) (lf 8523833403)) (node (node (lf 828750302635278472) (lf 15033794656) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 9150593984532266614870) (lf 12416622761) (lf 12416622761)) (node (lf 8265136760400524181660) (lf 738678302235164684) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358904033)) (node (node (lf 88521357582479) (lf 954857689203769368) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341855) (lf 120958292295692) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 7674692289463813898254) (lf 16443547813) (lf 16443547813)) (lf 3244331)) (node (node (lf 11745419427) (lf 8855392004271011168284) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575865442438) (lf 990890335318802468) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 70926084202545) (lf 9445804910420125663264) (lf 70926084202545) (lf 70926084202545)) (lf 3178861)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (node (lf 11342749833) (lf 810742502201393192) (lf 11342749833) (lf 11342749833)) (node (lf 1695883) (lf 1112503469786923068) (lf 1695883) (lf 1695883)) (node (lf 2056437) (lf 9445579739234849751088) (lf 2056437) (lf 2056437))) (node (node (lf 1216014783430647814) (lf 86871619387416) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 417811) (lf 1026943871886327904) (lf 417811) (lf 417811)) (node (lf 8120885333) (lf 9445453616455050592264) (lf 8120885333) (lf 8120885333)) (lf 139105067049149)) (node (node (lf 8043618172539944263818) (lf 131954281152576) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126003273486450842) (lf 806222407751811080) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510321745) (lf 1153018270220419084) (lf 6510321745) (lf 6510321745)) (lf 3318163)) (node (node (lf 106113677910173) (lf 7896161310237346398232) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268288241696) (lf 936826793187762190) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175112361) (lf 8117306067439661121562) (lf 16175112361) (lf 16175112361)) (lf 3178813))) (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 7084387486198430908456) (lf 1433647) (lf 1433647)) (node (lf 647183) (lf 1153057307581481030) (lf 647183) (lf 647183)) (node (lf 8389566565) (lf 8781587031169715273788) (lf 8389566565) (lf 8389566565))) (node (node (lf 5704491033) (lf 92369446043676) (lf 5704491033) (lf 5704491033)) (node (lf 1098981675319574692) (lf 1008916280579457088) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241869851) (lf 7674737322161552801800) (lf 6241869851) (lf 6241869851)) (lf 9445881521099734106302)) (node (node (lf 33537319477261) (lf 131956428636256) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187757) (lf 990890333439754248) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510223393) (lf 5903651735997144842254) (lf 6510223393) (lf 6510223393)) (lf 3211535)) (node (node (lf 319523) (lf 7895918118056491204636) (lf 319523) (lf 319523)) (node (lf 141300197630113) (lf 936847139119169562) (lf 141300197630113) (lf 141300197630113)) (node (lf 200119438671972) (lf 9445669799132769419290) (lf 200119438671972) (lf 200119438671972)) (lf 3162443))) (node (node (node (lf 11208302727) (lf 15033524320) (lf 11208302727) (lf 11208302727)) (node (lf 131404458762415) (lf 9298275998224501112872) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353743) (lf 792708304429219848) (lf 132506252353743) (lf 132506252353743)) (lf 2040055)) (node (node (lf 14429708439) (lf 11544100904) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 1117010368754810966) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861148) (lf 936826793187459084) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889590849)) (node (node (lf 18144022454287) (lf 9297861658262689251352) (lf 18144022454287) (lf 18144022454287)) (node (lf 9298023808194401632412) (lf 96760446189580) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15369789603) (lf 7305649321597894688782) (lf 15369789603) (lf 15369789603)) (lf 3178785)) (node (node (lf 8412526040113757855906) (lf 1144008873822109724) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125358017413252) (lf 990879886938439712) (lf 125358017413252) (lf 125358017413252)) (node (lf 140203773255855) (lf 8117414157129253093408) (lf 140203773255855) (lf 140203773255855)) (lf 3244381))) (node (node (node (lf 92919001325701) (lf 1008893187278503966) (lf 92919001325701) (lf 92919001325701)) (node (lf 1369155862660497448) (lf 1008911881190768704) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1744981) (lf 9445372551661757775880) (lf 1744981) (lf 1744981)) (lf 16980599003)) (node (node (lf 828750302635278472) (lf 16912842876) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711688377) (lf 9150666047623862812768) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976408625308) (lf 936836688792256524) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224686305)) (node (node (lf 7010483411371519295630) (lf 1116987275789402136) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114341567) (lf 130853897093132) (lf 17114341567) (lf 17114341567)) (node (lf 13208400238163494748198) (lf 8117459183229922230286) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440943)) (node (node (lf 1384489) (lf 8855446047466539712540) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 1112492473865175088) (lf 14027399367) (lf 14027399367)) (node (lf 7583965233) (lf 8781442902787499622436) (lf 7583965233) (lf 7583965233)) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 12416524425) (lf 1008900885806055464) (lf 12416524425) (lf 12416524425)) (node (lf 1712333) (lf 1153024867290284083) (lf 1712333) (lf 1712333)) (node (lf 2056439) (lf 9445624775231123537968) (lf 2056439) (lf 2056439))) (node (node (lf 783713206178758790) (lf 102264782405656) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466515) (lf 1144050656337707128) (lf 1466515) (lf 1466515)) (node (lf 8120885273) (lf 8117306057544056471560) (lf 8120885273) (lf 8120885273)) (lf 1153060609606975708)) (node (node (lf 2214830107) (lf 14228717652) (lf 2214830107) (lf 2214830107)) (node (lf 35738222026781) (lf 1112477078017802248) (lf 35738222026781) (lf 35738222026781)) (node (lf 1056865) (lf 1071960072789655564) (lf 1056865) (lf 1056865)) (lf 3178761)) (node (node (lf 123708011454623) (lf 8412679151501408124952) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421873) (lf 990890333842407438) (lf 106115691421873) (lf 106115691421873)) (node (lf 16712081609) (lf 8117360110635189665818) (lf 16712081609) (lf 16712081609)) (lf 3350935))) (node (node (node (lf 1105927) (lf 10201686040) (lf 1105927) (lf 1105927)) (node (lf 7449485359) (lf 9371783751342576058408) (lf 7449485359) (lf 7449485359)) (node (lf 14027448463) (lf 1112510068198965328) (lf 14027448463) (lf 14027448463)) (node (lf 16712114405) (lf 8117504250012521594950) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182981046451145162756) (lf 116558702215196) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1515699) (lf 8855446067257749012544) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 8117504215927661133832) (lf 14832853203) (lf 14832853203)) (lf 2105473)) (node (node (lf 6241361933) (lf 136355548954736) (lf 6241361933) (lf 6241361933)) (node (lf 103916399599773) (lf 78068748238860) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709890896033) (lf 7674539167076483022862) (lf 123709890896033) (lf 123709890896033)) (lf 3326223)) (node (node (lf 1351717) (lf 6641584557038233780252) (lf 1351717) (lf 1351717)) (node (lf 9445602264933327044768) (lf 1112510064575086618) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 200119438671972) (lf 7305649331493499338784) (lf 200119438671972) (lf 200119438671972)) (lf 3293515))) (node (node (node (lf 13355835527) (lf 702645109250031640) (lf 13355835527) (lf 13355835527)) (node (lf 855780697969049742) (lf 963865989312331822) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1080978823360118984) (lf 990866690986311688) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2039929)) (node (node (lf 2214797321) (lf 13423149096) (lf 2214797321) (lf 2214797321)) (node (lf 3825639465) (lf 1144037464077221984) (lf 3825639465) (lf 3825639465)) (node (lf 121510733455517) (lf 720660604922314764) (lf 121510733455517) (lf 121510733455517)) (lf 70926621089889)) (node (node (lf 34636831121423) (lf 8264852997332330070040) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362592315) (lf 103366105989132) (lf 4362592315) (lf 4362592315)) (node (lf 6778806309) (lf 9445471634152094990350) (lf 6778806309) (lf 6778806309)) (lf 3326241)) (node (node (lf 8412526040113757855876) (lf 7084360458003596869660) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027736550504854511682) (lf 806241101328810020) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9372026984762365821102) (lf 8117459193125526880288) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3162463))) (node (node (node (lf 7379454317793297612932) (lf 864783491928686632) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132503030849705) (lf 117661167353942) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443482325) (lf 6936669400828223897608) (lf 16443482325) (lf 16443482325)) (lf 17114816699)) (node (node (lf 50029859676187) (lf 13423198254) (lf 50029859676187) (lf 50029859676187)) (node (lf 1531963) (lf 9372063005305799114848) (lf 1531963) (lf 1531963)) (node (lf 6510272543) (lf 792723697592205324) (lf 6510272543) (lf 6510272543)) (lf 141303956250817)) (node (node (lf 855771900802154638) (lf 9371729699350954491928) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819226783) (lf 806229005224329230) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 8781587005880947834894) (lf 16040911015) (lf 16040911015)) (lf 3309873)) (node (node (lf 31339370061833) (lf 9297915704756752678942) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027399305) (lf 1112503468981616688) (lf 14027399305) (lf 14027399305)) (node (lf 16175194321) (lf 7674737337554715590692) (lf 16175194321) (lf 16175194321)) (lf 3244399))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 286725) (lf 286725)) (node (lf 97318121824393) (lf 1008916278297755678) (lf 97318121824393) (lf 97318121824393)) (node (lf 181425459019842) (lf 1153018270221000752) (lf 181425459019842) (lf 181425459019842)) (node (lf 17248952529) (lf 8781587017975575740452) (lf 17248952529) (lf 17248952529))) (node (node (lf 147336437276676) (lf 138550008840259) (lf 147336437276676) (lf 147336437276676)) (node (lf 1080961229026328744) (lf 139651399909502) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 712727) (lf 9445426594857286320136) (lf 712727) (lf 712727)) (lf 8389615709)) (node (node (lf 10404224882845128286226) (lf 139649654702126) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 94905178124558541550665754) (lf 98415821119502) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523538463) (lf 1071946878649925644) (lf 8523538463) (lf 8523538463)) (lf 9482770506746634698944)) (node (node (lf 10625612834976808796184) (lf 7822284261949826400280) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862583841) (lf 806241099852414990) (lf 70922862583841) (lf 70922862583841)) (node (lf 16711999717) (lf 6051252716781923729434) (lf 16711999717) (lf 16711999717)) (lf 3408183))) (node (node (node (lf 729663413244969092) (lf 3375485) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 163831125229602) (lf 7084333443002902364200) (lf 163831125229602) (lf 163831125229602)) (node (lf 663631) (lf 936857582130823238) (lf 663631) (lf 663631)) (node (lf 2056371) (lf 9445723854422925869104) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 9150593962542034059310) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549291054145634328) (lf 8117360100739585015816) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 2089087)) (node (node (lf 6241361947) (lf 16107765872) (lf 6241361947) (lf 6241361947)) (node (lf 35738221977629) (lf 891811141637423112) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321745) (lf 1153030364848504844) (lf 6510321745) (lf 6510321745)) (lf 3178765)) (node (node (lf 1008894837821505688) (lf 8855446045267516456984) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557171377) (lf 1112477079225761818) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117019166727536808) (lf 8781496940485470027802) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 1409091) (lf 1543626759) (lf 1543626759)) (node (lf 7449468943) (lf 9298023796645367906344) (lf 7449468943) (lf 7449468943)) (node (lf 1513271053890756686) (lf 1153042462899437660) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443547861) (lf 9445804931310846591046) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080579607) (lf 139648446742556) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 9298239982621621616704) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 9445804897225986129928) (lf 1810525) (lf 1810525)) (lf 70927023808625)) (node (node (lf 121508719730843) (lf 139654889193596) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472877) (lf 135800021008396) (lf 139101174472877) (lf 139101174472877)) (node (lf 140752589652128) (lf 6493974567954688507918) (lf 140752589652128) (lf 140752589652128)) (lf 3293461)) (node (node (lf 10773348921001831055364) (lf 9297915703657241051164) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15369609417) (lf 1112497970349654048) (lf 15369609417) (lf 15369609417)) (node (lf 13503521126143398363182) (lf 7305703374689027883040) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3260753))) (node (node (node (lf 22541666164743) (lf 711654507528044572) (lf 22541666164743) (lf 22541666164743)) (node (lf 1071961176664227982) (lf 1008905284121002036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 6051171642093026263048) (lf 14430150867) (lf 14430150867)) (lf 8523849851)) (node (node (lf 3825410057) (lf 12886310976) (lf 3825410057) (lf 3825410057)) (node (lf 3825541145) (lf 9371909876321398472788) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218653) (lf 936833390257324044) (lf 139103322218653) (lf 139103322218653)) (lf 141304359002353)) (node (node (lf 88521357615255) (lf 810742501127651352) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341883) (lf 114361222430732) (lf 8523341883) (lf 8523341883)) (node (lf 15369789605) (lf 8781442890692871716878) (lf 15369789605) (lf 15369789605)) (lf 3424553)) (node (node (lf 11745435815) (lf 9298023790048298139676) (lf 11745435815) (lf 11745435815)) (node (lf 963883583378350214) (lf 936847139790258212) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7584211025) (lf 9445669802431304302624) (lf 7584211025) (lf 7584211025)) (lf 3391845)))) (node (node (node (node (lf 548871) (lf 3539313) (lf 548871) (lf 548871)) (node (lf 97318121808009) (lf 9371909846634584522782) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679499) (lf 936852081955274803) (lf 1679499) (lf 1679499)) (node (lf 1153054011731607728) (lf 7305757426680649449520) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1171471) (lf 1144046255204073539) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 1008923975818674262) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 7674566185375712411656) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389369917)) (node (node (lf 102815008792731) (lf 123157785346106) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528610971) (lf 98415417589768) (lf 138001528610971) (lf 138001528610971)) (node (lf 12913288357932064948254) (lf 936845484885409804) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3195139)) (node (node (lf 10625756967207516225560) (lf 1008916277895102488) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862469153) (lf 891811142040076302) (lf 70922862469153) (lf 70922862469153)) (node (lf 16711999657) (lf 8117288053041151606810) (lf 16711999657) (lf 16711999657)) (lf 3391803))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 12617908397) (lf 8264952085320225423400) (lf 12617908397) (lf 12617908397)) (node (lf 7449731143) (lf 1071965574978715718) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 8781541995173441486908) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161240211) (lf 138548666662936) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 7896071256936496496698) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761947) (lf 7674692286165279014920) (lf 761947) (lf 761947)) (lf 141304358887615)) (node (node (lf 2214830093) (lf 123159664394326) (lf 2214830093) (lf 2214830093)) (node (lf 11658630518499585720348) (lf 936847137911209992) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 53332555735073) (lf 1071977664975962124) (lf 53332555735073) (lf 53332555735073)) (lf 3293453)) (node (node (lf 1008911880453062808) (lf 9298239960631389061144) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115288670369) (lf 846775146571595802) (lf 106115288670369) (lf 106115288670369)) (node (lf 16846282987) (lf 8781541976481743814682) (lf 16846282987) (lf 16846282987)) (lf 3260743))) (node (node (node (lf 4765048839) (lf 1638467) (lf 4765048839) (lf 4765048839)) (node (lf 97318524477583) (lf 8265105207707556298792) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271053890756686) (lf 693629111150673928) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1040503) (lf 9445804943405474496604) (lf 1040503) (lf 1040503))) (node (node (lf 10268893319) (lf 117658348077086) (lf 10268893319) (lf 10268893319)) (node (lf 1564823) (lf 1080980472224153684) (lf 1564823) (lf 1564823)) (node (lf 68725987057693) (lf 792711602964119564) (lf 68725987057693) (lf 68725987057693)) (lf 70927023743041)) (node (node (lf 120958896808090) (lf 7895909108658213191704) (lf 120958896808090) (lf 120958896808090)) (node (lf 7084401006900703232156) (lf 98417296834572) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6913040483) (lf 8781370833098833657870) (lf 6913040483) (lf 6913040483)) (lf 3277083)) (node (node (lf 125905424130181) (lf 963864888726962204) (lf 125905424130181) (lf 125905424130181)) (node (lf 15369674885) (lf 1112503467907874848) (lf 15369674885) (lf 15369674885)) (node (lf 140203907735727) (lf 9445525687243228184608) (lf 140203907735727) (lf 140203907735727)) (lf 3277145))) (node (node (node (lf 9740061028098481635332) (lf 1080949679992627228) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62126769446959) (lf 109963646435386) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134419) (lf 7674485120582419595272) (lf 14430134419) (lf 14430134419)) (lf 8255135803)) (node (node (lf 87971199107208) (lf 15302230116) (lf 87971199107208) (lf 87971199107208)) (node (lf 12416622745) (lf 9371954913417183887446) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811344028) (lf 792721498568917004) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304358904001)) (node (node (lf 105014166282383) (lf 963864888458526744) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575611) (lf 120954265763852) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 8781496933888400261134) (lf 1892455) (lf 1892455)) (lf 3309867)) (node (node (lf 11745419399) (lf 8265105201110486532124) (lf 11745419399) (lf 11745419399)) (node (lf 14027399367) (lf 1071955128611618852) (lf 14027399367) (lf 14027399367)) (node (lf 62129856716849) (lf 7305703376888051138596) (lf 62129856716849) (lf 62129856716849)) (lf 3195245)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716705222793) (lf 837764099965665320) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925339) (lf 990895284127760444) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 7674737344151785357360) (lf 2007267) (lf 2007267))) (node (node (lf 1216014783430770703) (lf 92369177608216) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1482931) (lf 1144037462198173792) (lf 1482931) (lf 1482931)) (node (lf 5839167513) (lf 6493992579054663139336) (lf 5839167513) (lf 5839167513)) (lf 141304224719069)) (node (node (lf 8043618171440365453450) (lf 136352327729216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 1112467182413004808) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838173) (lf 891816085010481164) (lf 8657838173) (lf 8657838173)) (lf 3326211)) (node (node (lf 123705863954589) (lf 8265096191712208519192) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268288176160) (lf 936847138313863182) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16711983305) (lf 8781388854094412939290) (lf 16711983305) (lf 16711983305)) (lf 3277117))) (node (node (node (lf 11074084997) (lf 3473791) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 8264979106917989695528) (lf 3288719399) (lf 3288719399)) (node (lf 7449731087) (lf 990906273405468723) (lf 7449731087) (lf 7449731087)) (node (lf 8389566549) (lf 9445669817824467091516) (lf 8389566549) (lf 8389566549))) (node (node (lf 5704687641) (lf 95667980976156) (lf 5704687641) (lf 5704687641)) (node (lf 516153) (lf 1117002671636545600) (lf 516153) (lf 516153)) (node (lf 745555) (lf 8117459179931387346952) (lf 745555) (lf 745555)) (lf 1153061709118619838)) (node (node (lf 51129505521677) (lf 136354475212896) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557187741) (lf 1071955126732570632) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838113) (lf 6493947546356924235790) (lf 8657838113) (lf 8657838113)) (lf 3244303)) (node (node (lf 11208532131) (lf 8264852999531353325596) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 936833392875012122) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 24428544100) (lf 8781641055673546145818) (lf 24428544100) (lf 24428544100)) (lf 3195211))) (node (node (node (lf 13355786375) (lf 15301959780) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221903) (lf 9372062974519473537064) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353737) (lf 846751500762972168) (lf 132506252353737) (lf 132506252353737)) (lf 2089207)) (node (node (lf 1253401) (lf 95668786282536) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 1144031966519083094) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492372788973043740) (lf 990869989521211404) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889525345)) (node (node (lf 34636831121435) (lf 9371648634557661675544) (lf 34636831121435) (lf 34636831121435)) (node (lf 9298010295745849426076) (lf 98418102239244) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15772475619) (lf 7674584203072756809742) (lf 15772475619) (lf 15772475619)) (lf 3211553)) (node (node (lf 8412490009117514285188) (lf 900815593455075356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125358554284164) (lf 1071955128343183392) (lf 125358554284164) (lf 125358554284164)) (node (lf 9372026984762366017742) (lf 8781496943784004911136) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3277149))) (node (node (node (lf 756688309476966532) (lf 1080950779504255006) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369155863667154990) (lf 1116998272247857216) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 7852499029) (lf 5903651732698609958920) (lf 7852499029) (lf 7852499029)) (lf 16980598971)) (node (node (lf 101165808427144) (lf 17047060606) (lf 101165808427144) (lf 101165808427144)) (node (lf 12416524441) (lf 9298240000213807661152) (lf 12416524441) (lf 12416524441)) (node (lf 6510305367) (lf 990879885126008844) (lf 6510305367) (lf 6510305367)) (lf 141304224686273)) (node (node (lf 720663361889681550) (lf 1135001674298916888) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12819325103) (lf 135805658841100) (lf 12819325103) (lf 12819325103)) (node (lf 16040911075) (lf 8781541969884674048014) (lf 16040911075) (lf 16040911075)) (lf 3178801)) (node (node (lf 22542605918217) (lf 9298167905236374257692) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 891811144321777712) (lf 114912455614601) (lf 114912455614601)) (node (lf 70926083956785) (lf 7305757420083579682852) (lf 70926083956785) (lf 70926083956785)) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 6789194545579406164104) (lf 1135001675372658728) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14832771277) (lf 1153024867290767420) (lf 14832771277) (lf 14832771277)) (node (lf 2023651) (lf 8117504237917893689392) (lf 2023651) (lf 2023651))) (node (node (lf 927828394254614662) (lf 105563317338136) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1482805) (lf 1144052855360962684) (lf 1482805) (lf 1482805)) (node (lf 8120967253) (lf 8781388844198808289288) (lf 8120967253) (lf 8120967253)) (lf 1153060609606975676)) (node (node (lf 18143888236557) (lf 14362935382) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311931) (lf 806234502379896840) (lf 68723839311931) (lf 68723839311931)) (node (lf 794657) (lf 1153024867290284044) (lf 794657) (lf 794657)) (lf 3211529)) (node (node (lf 106113677893785) (lf 8855401009271242670104) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691421857) (lf 1071955127135223822) (lf 106115691421857) (lf 106115691421857)) (node (lf 16174882985) (lf 8781442897289941483546) (lf 16174882985) (lf 16174882985)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 10201096216) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 900825489865179176) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040714439) (lf 1071971072536854608) (lf 16040714439) (lf 16040714439)) (node (lf 16712114389) (lf 8781587036667273412678) (lf 16712114389) (lf 16712114389))) (node (node (lf 10182981059645553180690) (lf 117658213859356) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1564857) (lf 9150593972437638709312) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 8781587002582412951560) (lf 16846135515) (lf 16846135515)) (lf 70927023841401)) (node (node (lf 6241624093) (lf 138554572243056) (lf 6241624093) (lf 6241624093)) (node (lf 139100906021037) (lf 98415820259340) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345474209) (lf 8117261024846317568014) (lf 141302345474209) (lf 141302345474209)) (lf 3178773)) (node (node (lf 29139809902627) (lf 6862945485923151052828) (lf 29139809902627) (lf 29139809902627)) (node (lf 9445602263833815416992) (lf 1071955127940530202) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1957999) (lf 7674584212968361459744) (lf 1957999) (lf 1957999)) (lf 3342667))) (node (node (node (lf 13355901063) (lf 711652313336627224) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176731410598) (lf 837768498280611892) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1080987069898670284) (lf 1071931485486940168) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 13872528070710259515448)) (node (node (lf 3825475609) (lf 131952670539816) (lf 3825475609) (lf 3825475609)) (node (lf 8120639541) (lf 1117024662405972080) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928845) (lf 738675003700232204) (lf 123709890928845) (lf 123709890928845)) (lf 70926621089857)) (node (node (lf 2214846479) (lf 8855148807692109463576) (lf 2214846479) (lf 2214846479)) (node (lf 4362592303) (lf 108856349188108) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 6936768483318561112078) (lf 7852564517) (lf 7852564517)) (lf 3195173)) (node (node (lf 3154452519) (lf 9297969746852769595420) (lf 3154452519) (lf 3154452519)) (node (lf 12027664488512300269574) (lf 1112485875990003748) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9372026984762097385646) (lf 8781541979780278698016) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3211615))) (node (node (node (lf 900812294652502150) (lf 1116985074618228776) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132504104607919) (lf 123158725492832) (lf 132504104607919) (lf 132504104607919)) (node (lf 134155184283858) (lf 7305604282303086018568) (lf 134155184283858) (lf 134155184283858)) (lf 16846250171)) (node (node (lf 50031738724379) (lf 123156980039726) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228358203) (lf 9298276037806919712880) (lf 4228358203) (lf 4228358203)) (node (lf 8523620383) (lf 846766893925957644) (lf 8523620383) (lf 8523620383)) (lf 141303419248833)) (node (node (lf 855771350710796430) (lf 7084360455804573614104) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325167) (lf 1112473779885522958) (lf 17114325167) (lf 17114325167)) (node (lf 15503777959) (lf 9445669792535699652622) (lf 15503777959) (lf 15503777959)) (lf 3391797)) (node (node (lf 10920724719606218145828) (lf 963864888861179934) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1646729) (lf 990890336124108848) (lf 1646729) (lf 1646729)) (node (lf 16175194289) (lf 8117459195324550135844) (lf 16175194289) (lf 16175194289)) (lf 3260783))))) (node (node (node (node (node (lf 548869) (lf 3441009) (lf 548869) (lf 548869)) (node (lf 11879653543) (lf 1117002669354844190) (lf 11879653543) (lf 11879653543)) (node (lf 1695949) (lf 1153057306105086000) (lf 1695949) (lf 1695949)) (node (lf 17248952497) (lf 9445669804630327558180) (lf 17248952497) (lf 17248952497))) (node (node (lf 17985282052) (lf 1080969471201927232) (lf 17985282052) (lf 17985282052)) (node (lf 1080969475564880044) (lf 963886880033259604) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839052823) (lf 6051252706886319079432) (lf 5839052823) (lf 5839052823)) (lf 8658067549)) (node (node (lf 10404368998033204142098) (lf 102266661453876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105016045559963) (lf 98418102820912) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913288357932333449294) (lf 1153011673150554124) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 9482770504547611443392)) (node (node (lf 10625756950164884652056) (lf 8265006119719660945432) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221944865) (lf 1112485874513608718) (lf 35738221944865) (lf 35738221944865)) (node (lf 15504023721) (lf 6493974574551758274586) (lf 15504023721) (lf 15504023721)) (lf 3424567))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 103915728511141) (lf 9297942731852075089960) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 1112503470458011718) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 9445804919216218685488) (lf 1859795) (lf 1859795))) (node (node (lf 188435) (lf 125354526933016) (lf 188435) (lf 188435)) (node (lf 103916265447589) (lf 9298167915131978907694) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549304248956272664) (lf 8781442887394336833544) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 8658083951)) (node (node (lf 33537051025421) (lf 16644636792) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 891787500996575240) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838173) (lf 990906273405468684) (lf 8657838173) (lf 8657838173)) (lf 3195149)) (node (node (lf 8265006124671624773784) (lf 9150593950447406153752) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557105825) (lf 806234503587856410) (lf 106115557105825) (lf 106115557105825)) (node (lf 1117024664419893416) (lf 9445579727140221845530) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3162439))) (node (node (node (lf 2617368583) (lf 12080144436) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 9371810772940340330536) (lf 61026049777679) (lf 61026049777679)) (node (lf 184724396580942) (lf 1153052358504087662) (lf 184724396580942) (lf 184724396580942)) (node (lf 16443547829) (lf 8781641085360360095824) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838675991) (lf 11544018974) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 9372026958916594040896) (lf 1466535) (lf 1466535)) (node (lf 53332555816989) (lf 693632409685573644) (lf 53332555816989) (lf 53332555816989)) (lf 70927023808609)) (node (node (lf 121508719763613) (lf 774704908015468568) (lf 121508719763613) (lf 121508719763613)) (node (lf 103915996946589) (lf 98417028366348) (lf 103915996946589) (lf 103915996946589)) (node (lf 1153045214430625952) (lf 7305631307199385174030) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3326229)) (node (node (lf 10773348927598900822020) (lf 810742501396086812) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758963845) (lf 936836688792412192) (lf 13758963845) (lf 13758963845)) (node (lf 13503584177088541343790) (lf 7674638256163890004000) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3293521))) (node (node (node (lf 9740061028098481635332) (lf 756690503801831452) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1450033) (lf 1116991675178090548) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 6493893499862860808200) (lf 14698586323) (lf 14698586323)) (lf 8389615707)) (node (node (lf 88520954929289) (lf 1638572) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639513) (lf 9150593983432754987092) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 990876586591076364) (lf 139103053717661) (lf 139103053717661)) (lf 141304359002305)) (node (node (lf 88521357615247) (lf 837764098891923480) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228243487) (lf 135803645329420) (lf 4228243487) (lf 4228243487)) (node (lf 2007269) (lf 9445525677347623534606) (lf 2007269) (lf 2007269)) (lf 3162411)) (node (node (lf 11342766215) (lf 963880281889751068) (lf 11342766215) (lf 11342766215)) (node (lf 1035941177416278150) (lf 936838890433151012) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584210993) (lf 8781641058972081029152) (lf 7584210993) (lf 7584210993)) (lf 3408231)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 9372026940224896368670) (lf 11879653541) (lf 11879653541)) (node (lf 1794255) (lf 936852088599216188) (lf 1794255) (lf 1794255)) (node (lf 111830139851395718072385586) (lf 7674692308155511570480) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 25840603750407) (lf 1144052852273938499) (lf 25840603750407) (lf 25840603750407)) (node (lf 434227) (lf 1117010366875762774) (lf 434227) (lf 434227)) (node (lf 135254360244374) (lf 8117288043145546956808) (lf 135254360244374) (lf 135254360244374)) (lf 114852675792889672658288700)) (node (node (lf 6862900449933387776138) (lf 13423345728) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 74774776741896) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843297) (lf 990888681219162124) (lf 1843297) (lf 1843297)) (lf 3227907)) (node (node (lf 10625756967207516209176) (lf 1080973871933161496) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96716463925156082222497824) (lf 891790799531458574) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16712081637) (lf 8781370839695903424538) (lf 16712081637) (lf 16712081637)) (lf 3440955))) (node (node (node (lf 106501) (lf 3359103) (lf 106501) (lf 106501)) (node (lf 12617883812) (lf 9150395800859894513704) (lf 12617883812) (lf 12617883812)) (node (lf 5302181903) (lf 1112519963132674118) (lf 5302181903) (lf 5302181903)) (node (lf 8389599349) (lf 9445624781828193304636) (lf 8389599349) (lf 8389599349))) (node (node (lf 945853788618670227) (lf 139648178307096) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1098981675520925874) (lf 9150449853951027707962) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6241869907) (lf 8781496930589865377800) (lf 6241869907) (lf 6241869907)) (lf 140204578824383)) (node (node (lf 4093911069) (lf 131955757547606) (lf 4093911069) (lf 4093911069)) (node (lf 11658900736126696767516) (lf 936823497270362120) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 70925010313249) (lf 1153042459476590604) (lf 70925010313249) (lf 70925010313249)) (lf 3326221)) (node (node (lf 1335331) (lf 9372026936926361485336) (lf 1335331) (lf 1335331)) (node (lf 141300197695665) (lf 891811142845382682) (lf 141300197695665) (lf 141300197695665)) (node (lf 137454927306978) (lf 8117504225823265783834) (lf 137454927306978) (lf 137454927306978)) (lf 3293511))) (node (node (node (lf 9597689991) (lf 14228217940) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221927) (lf 9150593959243499175976) (lf 131403519221927) (lf 131403519221927)) (node (lf 184725470445649) (lf 720650709317550088) (lf 184725470445649) (lf 184725470445649)) (lf 974951)) (node (node (lf 14429659287) (lf 123155906297886) (lf 14429659287) (lf 14429659287)) (node (lf 2023615) (lf 1008923977697722454) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861204) (lf 846754799297871884) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023611969)) (node (node (lf 120958896832669) (lf 8264843990133075312664) (lf 120958896832669) (lf 120958896832669)) (node (lf 9298023808194401697964) (lf 90167939727372) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023779) (lf 9445453619753585475598) (lf 15504023779) (lf 15504023779)) (lf 3293467)) (node (node (lf 125906229502117) (lf 1008900885000749084) (lf 125906229502117) (lf 125906229502117)) (node (lf 125358554317000) (lf 990879885126164512) (lf 125358554317000) (lf 125358554317000)) (node (lf 140203773485231) (lf 7305757417884556427296) (lf 140203773485231) (lf 140203773485231)) (lf 3178845))) (node (node (node (lf 1188972293469052932) (lf 810734803673841694) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 62126769446953) (lf 1135009372222488634) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698569875) (lf 8117206978352254140424) (lf 14698569875) (lf 14698569875)) (lf 17114833147)) (node (node (lf 101165808427158) (lf 16107536496) (lf 101165808427158) (lf 101165808427158)) (node (lf 16711622837) (lf 9372026971011221946454) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811278492) (lf 846764694902669324) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224751857)) (node (node (lf 87421577519247) (lf 1008900884732313624) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575599) (lf 135804450734092) (lf 12953575599) (lf 12953575599)) (node (lf 61029808365639) (lf 9445579720543152078862) (lf 61029808365639) (lf 61029808365639)) (lf 3326251)) (node (node (lf 15503581351) (lf 9150548916650155622428) (lf 15503581351) (lf 15503581351)) (node (lf 1646791) (lf 1153019921904435236) (lf 1646791) (lf 1646791)) (node (lf 8657969233) (lf 7674638258362913259556) (lf 8657969233) (lf 8657969233)) (lf 3244397)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 12416589993) (lf 864785697729937448) (lf 12416589993) (lf 12416589993)) (node (lf 1794187) (lf 1112510066856788028) (lf 1794187) (lf 1794187)) (node (lf 2007251) (lf 8117459201921619902512) (lf 2007251) (lf 2007251))) (node (node (lf 9961593105864873598982) (lf 11543969816) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1532083) (lf 1144046258291196016) (lf 1532083) (lf 1532083)) (node (lf 8120967255) (lf 7305649318299359805448) (lf 8120967255) (lf 8120967255)) (lf 141304224522429)) (node (node (lf 8043618172539877081226) (lf 138551351017536) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548349) (lf 806229004821676040) (lf 1548349) (lf 1548349)) (node (lf 6510321697) (lf 936852081955274764) (lf 6510321697) (lf 6510321697)) (lf 3547567)) (node (node (lf 106113677910169) (lf 9150539907251877609496) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268019740704) (lf 936826795805245454) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16711983273) (lf 6936768489915630878746) (lf 16711983273) (lf 16711983273)) (lf 3309885))) (node (node (node (lf 1122437) (lf 3539327) (lf 1122437) (lf 1122437)) (node (lf 4228259887) (lf 9150422822457658785832) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 990906279244038224) (lf 14027448519) (lf 14027448519)) (node (lf 8389566517) (lf 9445723861019995635772) (lf 8389566517) (lf 8389566517))) (node (node (lf 5704687645) (lf 98966515908636) (lf 5704687645) (lf 5704687645)) (node (lf 466983) (lf 8265105220901695832128) (lf 466983) (lf 466983)) (node (lf 745499) (lf 8781541966586139164680) (lf 745499) (lf 745499)) (lf 1153061708850118846)) (node (node (lf 51131384602653) (lf 138553498501216) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472891) (lf 1112519958971924488) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010214945) (lf 6936669404126758780942) (lf 70925010214945) (lf 70925010214945)) (lf 3260687)) (node (node (lf 15235063971) (lf 9371657643955939688476) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545760) (lf 1112503467505221658) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 24428642416) (lf 9445804907121590779930) (lf 24428642416) (lf 24428642416)) (lf 3244363))) (node (node (node (lf 10134610055) (lf 15301640259) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 9372080988917983051816) (lf 131403384938639) (lf 131403384938639)) (node (lf 8855446076609906966728) (lf 891787497707765768) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2023655)) (node (node (lf 2214797335) (lf 98967321215016) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 1080987069293920352) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441811996) (lf 1071934784021839884) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926889525313)) (node (node (lf 2214846491) (lf 774706007527112728) (lf 2214846491) (lf 2214846491)) (node (lf 9298023808193998979228) (lf 96765009592332) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1053968771944571042) (lf 8117306060842591354894) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3244321)) (node (node (lf 8412526037914533249156) (lf 9297942725255005323292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125358554316932) (lf 1112519960582537248) (lf 125358554316932) (lf 125358554316932)) (node (lf 9372026984762366017710) (lf 9445579730438756728864) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3293533))) (node (node (node (lf 900803497552822404) (lf 810740296400142376) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1369155863667154984) (lf 1135012670757371968) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 761941) (lf 6051225685288554807304) (lf 761941) (lf 761941)) (lf 17114816747)) (node (node (lf 1269787) (lf 98967723868206) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 9372026976508780085344) (lf 16711622809) (lf 16711622809)) (node (lf 8523620443) (lf 1071944679626637324) (lf 8523620443) (lf 8523620443)) (lf 141304224555201)) (node (node (lf 855771900802187414) (lf 1144008873553674264) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819325087) (lf 140749501890572) (lf 12819325087) (lf 12819325087)) (node (lf 15504007367) (lf 9445624756539425865742) (lf 15504007367) (lf 15504007367)) (lf 3211569)) (node (node (lf 26940786647049) (lf 9371954881531346681884) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512009) (lf 1112497971423395888) (lf 13490512009) (lf 13490512009)) (node (lf 13577380161132323012656) (lf 7674692301558441803812) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3162479)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 19998818338) (lf 1144008874627416104) (lf 19998818338) (lf 19998818338)) (node (lf 1810637) (lf 1153057306910392380) (lf 1810637) (lf 1810637)) (node (lf 2023635) (lf 8781587024572645507120) (lf 2023635) (lf 2023635))) (node (node (lf 927837190347636870) (lf 13423018008) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4094107701) (lf 963880283097710638) (lf 4094107701) (lf 4094107701)) (node (lf 6510256153) (lf 6936768480020026228744) (lf 6510256153) (lf 6510256153)) (lf 1153060609606779068)) (node (node (lf 51129505521691) (lf 15034024032) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504349) (lf 806241099449761800) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838161) (lf 936857579513495564) (lf 8657838161) (lf 8657838161)) (lf 3227913)) (node (node (lf 123705863938201) (lf 9150548914451132366872) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691323553) (lf 1112519959374577678) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117024664420122824) (lf 9445525683944693301274) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3408193))) (node (node (node (lf 1543577607) (lf 10470121500) (lf 1543577607) (lf 1543577607)) (node (lf 3154436111) (lf 7822284270745919422504) (lf 3154436111) (lf 3154436111)) (node (lf 13893165199) (lf 1112519963803762768) (lf 13893165199) (lf 13893165199)) (node (lf 16712114357) (lf 9445669823322025230406) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182981059645284696068) (lf 123155772080156) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1515687) (lf 9298167925027583557696) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 9445669789237164769288) (lf 14832853147) (lf 14832853147)) (lf 70927023841393)) (node (node (lf 51131384569869) (lf 139654083887216) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 78073311641612) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345375905) (lf 8781343811501069385742) (lf 141302345375905) (lf 141302345375905)) (lf 3195157)) (node (node (lf 55528894275619) (lf 7084306414808068325404) (lf 55528894275619) (lf 55528894275619)) (node (lf 581699) (lf 806234503990509600) (lf 581699) (lf 581699)) (node (lf 69826572574823) (lf 8117306070738196004896) (lf 69826572574823) (lf 69826572574823)) (lf 3178833))) (node (node (node (lf 13356032135) (lf 1008889885857701912) (lf 13356032135) (lf 13356032135)) (node (lf 1071953480082833550) (lf 864790096044884020) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1080987069898670280) (lf 1152996279987568648) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17249018101)) (node (node (lf 270361) (lf 136350717116456) (lf 270361) (lf 270361)) (node (lf 4362543145) (lf 1135039060915486832) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218709) (lf 792718200033984524) (lf 139103322218709) (lf 139103322218709)) (lf 70926620958785)) (node (node (lf 2080595991) (lf 774711505085333528) (lf 2080595991) (lf 2080595991)) (node (lf 4362592287) (lf 108863664209932) (lf 4362592287) (lf 4362592287)) (node (lf 1603345245797105700) (lf 7305703364793423233038) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3227941)) (node (node (lf 6912548903) (lf 7084387479601361141788) (lf 6912548903) (lf 6912548903)) (node (lf 12027736546106338197510) (lf 846775147242684452) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9372022478413690945710) (lf 9445624766435030515744) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3277151))) (node (node (node (lf 900812294652502148) (lf 1134999473396146216) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132503030833321) (lf 125357748748388) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 7674539163777948139528) (lf 1761367) (lf 1761367)) (lf 16846119099)) (node (node (lf 50029859659795) (lf 131953073193006) (lf 50029859659795) (lf 50029859659795)) (node (lf 4094124059) (lf 9372063014101892137072) (lf 4094124059) (lf 4094124059)) (node (lf 8523571287) (lf 891802890870751244) (lf 8523571287) (lf 8523571287)) (lf 9482770506747171700960)) (node (node (lf 1318945) (lf 8264952076524132401176) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 806232303759261710) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 8781641049076476379150) (lf 131407143297191) (lf 131407143297191)) (lf 3424565)) (node (node (lf 10920724719606218145800) (lf 1008900885134966814) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399305) (lf 1071955129416925232) (lf 14027399305) (lf 14027399305)) (node (lf 141303419363537) (lf 8781541981979301953572) (lf 141303419363537) (lf 141303419363537)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p31211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x107429d84588213042421987669e7f107429d83fb08b11d9e3b38cd09e7b19d41884f318a3a038c0c74f2388623912783ce890fd51e5629f8ed88213042468a8767805e3c3a084c767084a04243ca8f0702ce10c47918f310272338a798c4210256049c6908f2f883a14ec2fd845c9e47348c0938dac9e0f1d9c21281090f2a0464040826708423c8c79e80a1104614ec11987771e0e06a23cac4211a3e1e540938f2b02ce36a2783c38104e91e5668f8f31196504263b3879502a2059c2db87f302121f84671872d01111e567a18767084a3cbc13384210f2a3cac79e83890a7610c422e8f070bfe3cfc65c4f43884a3cbc3b38267083a3cf40a881671e853d6611688ee9e7b108479584311e0e08b447788f30bfe1a7a783cf3d196d1d9e2108f071a2a3cc478785b7195600143f5804f10423a543b38f558466087a783cf551e0d3d2e0fb8cfe9e0f3c1c1c3879502a216dc1c384210fda208c3aa8777030a09d41198f4b0fe61f84396808901b6315a797cf091a3d1e5604084211e46208c3bb827504ee08cc05180170042013c2db81f304ce1fc43f987ff0fc21e54396808918ae07dc7978cfe9eaf003c73b4f55827204bc6784f078b6e3c1c6784f538f361cba7a8c0d500d13d3e09380889e9b100441f4f4b809e3a527a4c5f90d56176a3acc7ff0eb13d1e3bb82749e8b1d9c41087749e8716dc0848ce31e1636aa084c40102121faa7a0c8230fa1123632c848c9e7f3cc46924f3d9e62348a79dc533089d3ce63f887d509a53cde321869c9e6b04dc2694f2b81023caa799c7c11e593cc60148f0e9e5f0cc414e822d03a13cb6298844e9e57013c04e4f2982660222793c0891e4b1cbc3cd87c9089d3c8e3f685b69e4300a40434f1f8816101c2bc85fd0bb13c760a381ac9e370a740eb4f19805201aa425c11d10963bc23a6c7ff0e990426410874905fe042278bc03700f53c5602a83f107cd3c4e0dd822a9e2307bc12e4f0f9dfe021a786c22705013c2e346813f1e1316dc783ce5501113c162db8ee50fad0e8e1d183b105a93c0e2068f0185360a640124eff9caa16da77ec0e900ed3bee2bc83ef07cd3be634185b69def1f843bd4ef58f921f64223840109a13bce28c851b0a223922778c02f025a0212777c07900ee0bd40774eed82d605b416a4eeb806e0f4a774c02f01163b9e72a85b49dcb1f843f94ee380720f52770c2f501e53b7e068848a9d4b19541bc8ea48d6b195435a4edd867a19d434e4edb852a0bb4157430f852e0c3a76cc5ff08b93b5e0d88e528e631cc4410871a9dab0b0415e817c9da700f4768c0870e4e208c38e80688f7b1ef42024ecf810e3b362238ecb8e5e1e6c3e4430f86ee0c3a331c6530cc53b2604387291d8f01ac762c8170e3d3b0e3998ec190461fb273ac6531ce93aee17b8e74860b032c077429185220c12759c2bd01dd20be418882e90a712dc0b0810687770b341dd484b8e4a20843a4883f8152041a0c8c84b1086064475d883f032a3aca425c0831b3e02040b08d66832302040c8808302e90646760819110952146083884f9cb61c92425cc0710a620ec24c849f10a2213c0698465091a0fbc4254ec19d7620fa75fc46509193af601780849d77020c6cf81211a251e8e3d187a510591dfe40f877e8f1720c43c54eb986fa1762736c1fd057239b43b14781827a339a38bc7170f013ade32a866f0d613ad6270814a9d67020c04081749d631e8440ec81f10390ace14a82b29017020c14b880a9d5f0a5417482ae82f31df440d417582ea0b340bc4ead824a336a755c1871d531c9c753c8230ea9203e38b87a290170db418747e990161fa238cc719101e183a1dec2b9077a0e3a3bec8290ef93a9633d86b48f071c643c182b88ecb1e8440f87649013202c4044ea38c8e0ac2165c65506fa1ad435b8625049e0b52156c29505590ac614a82b084c319bc359425f84be0b2c1304ea1819203c20dac1b503e11d0e3ff87428d4712fc088461b82d2059408a82970622186c16a42ab852a0aaa34fc6a30c261a7a74fc9bf14560c7c5194e9d8cb2033c232848a9d370a5c1874e998c861a821dece6d0f3903d6309862308f903b607a82c101d90ee61de82bd07713a5e5608af70dba2bea57ecac315fa1b0c57f499f875e0e8416a477384960ae43b9881f0f0d265e4cb82cd0d6d265e32a848b0c461ac24cac995132e267c24889a6932b264c4cc84931329264e24b849d13253a56040809e9d27034c1bf848b0c461ad2748c0311d1f021c746c2731d171c9c411877683d3020404e809f00f201dc069837b05ea07a2744c8210ecd3a1e39587d58ffe1f52320c6410c591c4e389876c8ec31f843b0476990461da2742c0491d0708f40494e818126395e72b87689cff10ec22d4e538062394c0434e7d887217ec22d4e7b83ee39e6021806a9cef08ec10f4e758c72198a739c021003639c610c80788f4f20843d34e6f8bce16d2736c8310f0539ae06d81869cd31d9c41087249ccf01240494e65842601e2731c43908b539863928e5f90421cc272ec0e705a9396e41087489cb31d2c72bc8230e6539563f987e10e59394e0e28e518e521d7e40b875e88c310ec04f445f88be101c23044cb899618d434741e98cae07a416a41cd8882028a0e4c1c9039a0092727c2f1033a03ba10bc217040e0b522b8c54d0ae1) (ReplayFast.packedGroup 6 0x20404d41cd81020732051c08101451ac632a86b0862b0a5c18a4313852e0c4a35cc6550d711ace32a86b28223020c08846b78caa1ada057c29b015d0abe14a82ae8b03195c2c041b9853206e204ec08101391186040846089131964244448b8cb2122a247c659091d027e220809e9fd710ec79541bd9a2e06f47148e0f1826303c7f5808100b610fc74a809d0466093412a815102ce3bb47198da1075a12dc7fa8ff9035a03a4656802910a13fe6287853d1c6a1a9c7fbc5c70a161ff43efc7ff0fbd214609088509feb04640178851815221440454feb837a38a47078feb1fe701541f880371ce13fc61f880789fd735ac6568fe781c23f8e0148ed29f9f00e420f847b0ad60f5a7e1c4bd1f8527ce0178cad010a27be01e8fce837b383c6098c0f1a2e3f8c6b58081037a013c4f78119024236840b386a3013600640558251049a0b54074821500e927be68b841f1dd227ae2ac89e987fa3baa400c407081e13aa3fdc08102ce1a8c0d4801f01560e7c1d6809b0e5f093416a47278fc220020decd170e5e0ecc29e81bd023206a40b38fe6879715842b3862c837b32b40218d17077e0f64303853d076632b460981bd0e4e27a44f981ad03520f2c06580f113d6123c330849d092227ba397ce35195a010c68b83bf0e5e046424183dd0f56205c3fd8fe70102059c351801f013a026c22082331c661d0635385c68e5f345c656802900860efc045872f0f361ec424183dc8e4f06f420f808101c23fac05280a91b42059c35141bd883e00a40a18da1015203847f580391bee022c39287270e52208441188170e161c743a0801500da06f405c4feb80523fac2398fef81763fb63a088170e52022a7f5c3d70ab23ba27f4c44104aa17627f3c1211b413f961d68fdc9fc7345c017848300920efc1ee87a91fc3208c39380869fbb01447ee4fdf873e094c1444fdd80a60b527edc72501153f660158fcc9fab00a47ea4fd781c21f2403487238f361c8a7eac0851fa71cbc3cd87c908913f460428fcf8e4e208c38e8fcd81c201a203fc21900fb01f400b807e9f97107429c845c9f931a342694fc780863c620edc0431f51074e0ed801b03a5027e040805904ae027a7e2c16f05a93f0e25d862c9f83002c0334f5f88563d7a753c21b05a91d2e411874a8fa33a9c3e84fbf8b52169c2a785808cbf197c3844fbd806a084c0ed4fbb88360f427dcc71d182f208c3934c15982a305c16a4fb781c63ed607688a89cf300ac73c4fb380563ea27d8c03907a53ebe33c86b49f5b1a342db4e8b9d1609d27d5c72710461c747d4c0e300d13e9e2008f398d1a3ce2488c91912221b1c48a4fa58a5e134a3a4c7490176208439e4fa3870e09d2084c42b02110cbe1c4832e9f4304e409e8d269f3f11943164f9d8cc20b5279ccf390b6d2046408860e9f3315a40eb4f899f12042a7c7c2ff18fd3e3601081d49f13003c1114f6d8e923db40c44dcf8466054405047939cb61e4a3f9c6890b6e1fcc3f0872d1ed1062e2ac85b4821304240c58f8f1b9e3e2471586871c5e14fc7c64f899b9e3e3c0c5853b083a108422e84310bf638b26e7cf8f031604247c48e2b1a2a373c200813501121cbc3cd87d91f32143c7cdc47709a13e663438f8d1c5d3e5e0658eee9f13062c7c78dcf04ce3e2429c8e2f07720e344898455121d3e260c58dcf1f1e099c7c48e2f07720e3429189109f1310c4716841d1f113e560ab8f938a3a39aa7c8c0df005602ea7c7c18b084a38a27c1c4d11e9f3d043e047ed8fda208c3e04f278a5a04d47934f23883e3e0a0c5c1091e46062c2198f4e9ed304e404443a387f2116a0c5c3a302123c8c0c58f8e8ef70bc41da82cd01e1062e346877b0a1e1a242108e430a7e3da41c3813301121c9c411875503163cc40a88f2b19691cfe411873e8e3f205c38f806e9f1f042479186890d1a390c1d18f8d88423e2e302841b08b93c8e1d181091e461a247c58539086635da7c5c6891f16107421084331db235da7c5c433086235d2791c3a3021210843448f230a1e14ec29c8ddf1a4a0e1c09980890e4e208c3aa818b1e6205447958cb89e47042479183a29f13108476c4f878e561d640c74f238d121074210845d0bf6108420e845d0c0a3c8a7c2c03907ad3e0e274847b08f23d8a7c0c0df01753dfe2fd84569efb0fe43b34f7b902e1d027bcc3f908b13dde0f2825c9eeb0384037c02b00dd0c4614b83109ee7181422b4f718e923db641087529ed31a346ed475b8f361d6a7b1cf5108313afe32c8ebe9ea316b42d5862c874704241d184250d1a38ea050c08101413d3e3468d728ef71a34690476d870e062a1d1c1091ec6107c2128d1f086635c43448e3f0a7a10847b684bf1b52049c7a7872d0e4a1c9c3f0882110461fcc3bd876d0e921c742da8f690ab20e8c0a88f4c8747020429e8c23184e3cac0518cb3002e00ec02c805700520f5c1d184db1ea2069a7b6c683080213bc2748119028611cc7b64f6f85fe042a7b6cda9011200bc05487250e52208440b87490e82042c19080c09ed70e8c16a86610e113da61198275063a08827b3c017004208b40ea4f65846608827b1c421084a347c6ec8f2902660e1c219872d0e4e35c43f088230ef61d5413a82331d2a013c7988cb29ec308b44e54f5f884a10c471e4f5d847609d27adc7eb0b6d3d0e04184188ecf)) (q (ReplayFast.packedGroup 6 0x3682801c1510e4a404472f8e0f1ed6303c6d08c13825227d2607cc0f182605a40b28205095a1e1c1df8e291fe300dc02a8ff093eb396c259902b020d058e719819b1c62058c707901110c9058e0cd8e3113ea400c0b1886582763af20b1c26702fe3034608872d0e4a3b942da85b70c661a1c3428e35076612b43c383c30782183c407813b10ca21ac0b18394a05700443c3502788ee135a801c1191d7a0464287819b1c621cac3ea84ad1f3527d60cd8e31200627d2805c03d00d1400e08c8ebd0232066c718872d0e4a1ca477287131ef616dc3438e35076606ac06a814d005e11dc05d80a5001e00443c384ab022e3f9617d822293eb06a41d98e350d3e04ec343852713e93d961cf8fe483e332b40dec0290109066e0cd81bd08663d920dec1bd033607c470785e713e738cc219842b200635aa0f8c19b102e402a0dec1f1037a3d92127c2551d2907c60cd81bd1ad6205c707810900b610c43d28e32837b10cc0cdcc0f182606f42f081f1049e14f40cd8e350bc617c47198e0f13e635ac0b6816b04aa407e10b828893e706f4127853d1c6a17c470781f1033606640a885e113e61ccc39a8c170f563c84656821900fa0fdc7148fcd89063ff24f9cf6b04320a2403e823307ee025c0248e28849f40640f881bd13e61c9472f8fcd1c66093c7b2cf651ad5093e0a88f6b049e405680a8e0ea02710f42bc85d8849f1784127819704320ff403e424f981e304c0d680cb01d2404c102824ea02705440b488231b413f3639687130e4a17846078c130bc6179c71a8e0f07663f346b587fb02da05ac6d08217096e0a243c382331fff004c10f4fcd8e4a397c396871302a23dac10c8ffe9ed732b412bc03d012107c680c81bd0bc227cc39287291cbe1ee476281f10a7a38d42f185f11c66383c815850f181e304c12b8da10d46006400f80ab1ed6086403a8fdf01d20684127c2d5049e0a227b5c02f1f9a32b2410c43d07c9095e0b084b70a1211fc2418e29087a15e41f5803b012107c6392872d0e263d4c0de85e113e6303c60981f10be2179c71a8e33202635ac41086a3097e044c00f80ab039a096412b87b71ed5404e0f889f30e4a1cb4389901f2025158e2b185758aea155a80fce5f203d07c60de89f31c1e409c0f8902b9ad640a612a89ef888202820f8c9f3037a409c7078c0f182640a46d086a3003e008c05589ef034a06a4074839f05aa0814127857b03e127be656802f13dd40a63928e5b2003048480050279c1e38cc2f18e35076606a2812c03d203b09140494ff9807a024a0ded01d1ad606f47b2c167104e36823d1c48307b906f680c901d1ad606f44f9872d0e4a3d4c38987a31c66208435184bf0226007c17d8f65039920861338da1104208cc12c8e9b1ff2088410f80fd00261ef2410cda1039a016c4108e288f471cb477284c502fe16dc2da863304761c9c77b827504e6171c1b082df0d8619941c987a30d1d408e21f805b0145407680c901d02a206f43928e5f2029407680e9019037a27cc8088e330472304c0498e67012a00ec01e8e2902c232b421e8da10d463b7c810c3f107c93f3601e8fcca03f058480a501d8e66406e60b9019805e021a80bc0870002024a80ac2390129404e6d084bf02260bec11c8220a0231c9472f872d0e4e08f47fa8093012a140c0068786a01f19ec1bc8310a01b08f4733485382c2214c00480909ff308b443489c9136204043c34ff5847a171a4f9c1431b4227cc20084211fea0544219842b1ad63fe4714500b886635aa804c1511029401e2bc83e6a00b0efc801ce291e7b016c3d249f3823200bc0458725028636844f98f3d023200bc04587251cb6050c6d090018152214a7ffc2890466087c0058096842b0fdc03e4205840a085416a4ffd80920f724f9c119005e022c7a981431b4227cc6b58827104238a47fdc43f1ff3016c04e4821877e20824f9c11913e53f5601e87251cbe024a7a4c559045a087c0d7803903a93cf66b588271e5610fc71484b71df70efc3c349978472264e04988518016087a41cc41f1dd520c611c8e66905310fc02d809d104f0544411c4b71029208625b87bc903f08e404948178842028404e825500b638cc2168e288c37020c30d41e9809e07a240ac02f10a1204e2118fd49023108c224479588721e523ffc5ad1e911aa632a89968cbb128c4c945718c9e15c22b9c64f0ae5192e325865c8c9b193435443e1877e0f821edc3bf07b50f7e1df83de854b0a3c15243dd877e0f723dbc2971e791e9621e8efa8f231e943c8479b903e1eda3c2c81f0f091c563cd87148f331e6c3cc476f8f361dba3a8c79b0ea11d1e3cd87468e771e6c39d47b390461eca00ac82300291d76411875c8fef20a440847e59052209a3f0c8290fc91e36414878c8ee320c43b847978fc21e5a3edc7ff10711f363ff87cc8e1f205c38747cb902e1f2a3d5c8170f551e1e41087868e17208438547bb90421fda3dcc8210fb5183e40a860e8f6f204c30744058f7210123dac7b708091ece3da84048f131eec20247878f66101215cc78905711e163c382b88e1b1e1415c40158e1a005238ac71500291c4638880148e1f1c3c00a470b8e160052733c42f1ccd3aee3298eba9dbf11b476f42618caa0982351c0830d453a4e32a8e928227020c089410f8106043a08ac0830229045e04181168137) (ReplayFast.packedGroup 6 0x11dc06f84d1030e12ac2598151215636824f9ccad083e38a44f950c183e235ac656804f02c6374406f90c1013942e61198e949c530ff4656c1631ba232b40718d1703e235ac09690b91c5206f439587591ff643060b18dd1217f054428e8186a17342e468b50bd83b6010c85dc42b200b120c80250b982c6374465690b78052424684881da9097055c25b884a8c1f0a443c8860ea16b055c25b8106a0db04b48368fa8a167015c02c82d49f8b05c47e241f19a2e00bc8598d1703e238c40b18dd1026a021439587d50eb21ca47bd852908ee037c26881870956054485550b383e238c40b18dd11a2e36842598153109542ae68b81631ba238c409a814f215542c601081d6a15f1e0c3b181fea15b088c7348088a15704440528f8188ee3e02854ce570129429e0ae851d214b42540c390a38eb21cda850c0df2135427e01a8076a12b10cc84a509981da22427a6c1531e9a024284bc0a9017507c60f88d17212e38a401781631ba204b477887291ef6426476287251cbe3ea46568055200e38cc21a9094a133107c0b18dd1001200f465680372131427606d909b81da227a84cc3d108e63e0284bcd1702c6374421780491de21c9472f909582ba02421bbc3770f6d424e07680db112107c668b81631ba2424c714812d03e1411e071900a83e30fc482381631ba20fc40f88caca127424c01781631ba20ff40ed8caca127058c6e890918e3a3eae60b8ef083e300a47d581f0a11f3b147d45007887a401a846c515099d422e11c903e8e231c4c38850898e861caa83cc63f20f1421e0b08814a10b110404f8eed1e55093e220824ea0eb08e483a8e66a107191c159508182a21a8a83fc769102f06c440b507d9e423d4c3de507b8f661f7283cc2ef0cc541de01181d49f730bbc1574f199e423ee478c50759fc21cca839c167014541c6260862ca0df40a412a809f02da05ac7768217075a0a2241fc121107d3f46014813b1fa141b67dc80848fd33c843928e5f0fd141ae3898744a0d31f74284506789062472826c0372099264e39687250e26397c4c950658e163f6a831c1f701c201b2830c2eb0c920aba82fc66f0d7140961bc867b0d711fa621a902485731fa415c505d813a015c16a505b88ca122a0cdc435033541663a68404a0af192476d5055895a134272ec0e91cb940ee256903aa0a73d4c04250518a121f7c3d6504f8f4e1c6a0b1c1631a2d41361f8805500ed412e0548125020d412672f8090a08f00f465650458e66024204bc0971cae087a821c6870be216ea820c01f00ed40fe0d8821ea07b15e41f1503b8a22134281cc233012540de02a8024a06b1a1c2f885b6a0673a741f25031847240b4817c733012540b63b482391ffe1eca38ac1b10e2a1ef2802c71b0f4e0f727b5c7870fd5304e43a821e98233f7403a49f38ad23baa43ac76f0f79066e01e8e8282c7058c21889f282c7066c718816310c90fde117828a82c7058c0a8872510ea35ac0b38c131b41058e0cd8e3107ee058c2208f2b195a3c84802872482c7066c718816310c9158e0db8562981f1fdc3f341638e561f543968ee507ee066c7188c0f1c5212b40b185b9182211cc09d84d498231564606c7a507de005c1ea416387ee303c714885702c632b242bc0550f49058e0b185b10e4a066c7188d6b095a1e1c72f80631ff23dac1b38c0d108a215c2b48230981b304460683c107861a14345860f101e1a1c71a817f04ce0ecc1ca8848a057149c8134c0f833640ac71843f7833638c41fb88650e5a1c947a98713205a303c04e8233003e016c7148221077e0bec3c384ab0966045c6d043f7833638c44328d6b1c66066c71883f7205e32b402a902b1c510fde6b581631c66179c70785e31c6a0ecc0cd8e310bc240bc6568219051640ac71483f700f200d4117502ba0561c92817c7251cbe409280ac57707cd3d2610c8288902f091410f4163833638c40b18d6b202a1004210881702ce368421581291c52016c04481671b42054439687250e26396c083800f1eaa3a5240bd01502c635ac40b8e0f08423cac656810900b6028c1198f210e5a3bdc13981f71bee07cc77285b50e263d2280ac1631ad6066c718901502a2059c6d0812918261c940444c138336304c7185015833638c4432819b1c62058c6b58725202a38cc802d005095a1e1a80ac72d1dca1c946b590151c1e05fc2db85b50d0e1a14345902d1e5632b4392902d0e5a1c9c77b8f53181a3044607809d0466016c2e385c504e609d4714854d03f60d841df83930f0e1e84257879aa05b10fc714902b895a3bea80ad0291c6621946068c110e5a3d4c77287270e2616dc2da86850d16303c11985c70b8a153410f822100260d943de84af0c1e12cc3c88290981f026c02d8e29077e12b43de49f5887e016c11980a282c710cc0cd8e3102c6219443ac15103361c9472f901502a2397c7b58e3110ea04a4607487582a2397c4fa8f6a82c7066c718816310c920de3c888368ad715942b5862c82c7066c71884ad02c6383c3928e5f1ea61ef4006881e82c7058c0cd88751c61404600781c49d7b039c102487584ce1cb47728f5302fe303460885b50b6e18cc34386851c6a0ecc30084ad0f7a0f0c1e08875110e183c1af880f0729058e0cd8e311c663af40b150039d821ecc26485b69d7b04ec8018ebc93eb05444fa8c0f981e))) (q (q (ReplayFast.packedGroup 6 0x2c45545201807a3f624c2c94912fa02dc4c251ffa22a01ba8fec05b087e0f9281ec43d207947ee067848ca3f30b3415e80f2a3ef00f42149149a29201a28fac017216147ce21385ed089147c60148ed0a3df107c1eb51ed884647a28f5c02303ad47a62908446a3cf037c4504ffd883e00dc1eb48bb885e3ff245bc891116e02d445d49e39292276c05a89e2a3cb10a4223471f8e3e1ca28f1c16104ad478609c808aa3bf107c1e751dd887602728edc4df0c861a6a8ecc37f0d6d475e2b58f84a263109489851d5815200bc569810a94bb0a5452e91d514d20c8c4e351d594ba0c8418f89d094df0a8c5ed4a5d852e0a545378a5d065627228e9cb4302c22cf256cc297052a2b628e8c4831a15197e34a865e94d7051c1a94a07940e29dc534831914dd281e5038a6b0642297a503c31d064e2972502ca05140e125c50151cf819a032401251cd8852024a2e5c5cb07cd472e01e8043171947262fc85a8a2f7051c34b84ec95b3051c1d5869706a1214e72d8e5f0866214a569c74d0e56022a4c8c649056123c647588e9092e23c2419c66522f61a3c3f28832872f0d7413481dd072d12665698499131a125c4c844998936126456c4ad3959e262c2518ad2a38f14648e2c4250899470e2148448a1af18c486b4807903a201a8e0c78b104946fe32b86550ba92b9e0168ae3807a01aa570c05d07cd265613a90fd1ccd19764ca865d15c2126424a8ae695c32b8c24f8aea8cbb128432e849b15c146f67ee807aa3771c9404351b9887217fc22b51b788ee46a28dac4270f0d46ce2f9844aa36315641ea51af8f8244628d6d11d089546ae2f385b6a35304ec8d3c8651d0e13428d2c7c1089113ce25684250f6513b6276840909e5468e1bd825ca3431494223519f823a02223b2cc171cbe1d94042519d890612928cdc43b08b13bfe77f808aa333050c35141e9806e0fc40f4504b8966412a8cbc23308c1465623b903aa3271d443ec519185fe1ef43b78220a31f059c04e518d9d96112a3b2c001012119ce02183dc872f0b7c1cb46138d6e1ac415e86130cc507ae0128f0103d60b521cbc1ff0eca0e5a338c6710ce610628c5c2f701e50da61b4864ca31309640b680a082b3056406b8186a30f08ec1105185883e10628c1c41d0a7611728c0c66b052145fe02d917d887e3a528bdc6650c9945e6361917786c20e4a8bac41b1dd545ce2f98810a2e310a4224911f012545be33786b4a2db10dc1f983cf07a2160c00b83e6a2d7058425b90f5012145a60188086a2cf4444408516586fe1ae28b1c52b22c317a42224f5b8f0e3d6a8afc1b303c2087a837c5fd20dd1fee0a187faa2bb050c25f84eaa2b7192c7588390a2b304041114fab9f561f028abc11909a5455629991491f51454e7659118a2a33d4c77a514f8052453609a8084a297108c29981db22934454223514785f6451625f8114a2871a0c27751419d8a3f6289fc0431fb14126824871a9fcb1da460b87b3010e12ac0028fe5022944f609484b309a144ee3b48c170f66022404380fd000a088a89cc405226f1f5426751358ca61682832c1b120c944ce0438c170f8244c628c8446a00b1094802512fa07612b4860512d807215a41eb5005808600ac070900500d144ae015912a9e373c6c05f512b810e448e60b91230f82111a894c4790c59448e02187250e521e9c7629122a24f06c400a4fd780563f5a892c0e10175448e034849907b944861d9828aa23f1cec3e4511d8f0e1efa88dc0a909661c5268bc0a91a2d44662968446a22f1efc22251158e461f22836c02920d9444e0d881c4a2231eac3e14f4f9e9e135a880c24f00b24402887c5b50fda2042886c029221716d4884ce55010d441e01491059022440e7658086a20340a412a8eed075a082c140508f8056423a87fd01b0f8143f672f87748a9f154c2a780251dbe0fa287dc2ed01dd43e62558114a1ef19c42d750f58e761ef2879c3d107ca11e424550e78476439a878c02d2179439e3de87510ede439a877c3630ee543b60f98284a1d710b43d950e98012019a873d0db020d4396024842f01211ed63d587b4a1c73b043aa50e18e7642526e8c0e31ba1437e21e8f62a1bb08f404a4377822a0ddc08841e9887e01540f450db801e087a741c4351d05436672f90d4a1af0b7432550d5848a399a869c2d104b9433e86780ba92ab1a9c4aa50d189de13ac32186710c59433e0048068a19b02a485a467b8cf60de43594e81848a3a0440b50cb8ab239ba864c7cd0f5942960ae8517214943063ea8404a0d3368484a873b0fb1411612288171cae399a7cbc5c50e4e1ce2753c74b20d138ce7cb8076892312441ee4e0f87fa0f426e8c03d214d345e1df804902a6005482241e987ca07a41f341f18bce3ba20b1cd1702c6374409681f09ad7120c5464cad81a6123a0f8c1f121921cac3ac90c093e7082475341f182c6374406f8cad006e07c46b584411c66101c68b89f30062013c040808b0e523dec1fe8eeb07a215642398ee90176179c0528e0f1ce60092864cd1702c63bc46e850c7896e431621887868e5f02743978e94a18702ec855c7470fb137de01180a503ae0a7405c49f393e637da397c37b0e5d41562b48ee29c6311b42464e2982a202726d0c51720a927ce68b802f13e6345c71881631ba204d4042872b0faa1d643948f7b0a52) (ReplayFast.packedGroup 6 0x1a1c89c4eb99d721752949c03525250e7e0b4839f03514b0621b83f50ecd4ad67bd8756a5371d1c3e4429385260a3c06d80b8a47b021c91e872ca4331c4c8d4c72d203145d61f88eea9d7b0fec8ba4e358a72115a709c423243137e625f814509e134760a0830702d2043a102c20500ee3af403c420580a6014472e820500f932c625691a8983f00243aa873f0175011e60f8e13256a38d468e80471962040494d8df8a57f164c22d52bd883a39f27f5cfeb2346407260fcc1f008e32c495a92bd1c6918ee33186150c7616042d152bd87fe086403e8609006e106c8ba92b91f764a746d3864500a63efc95dc2f70cc54ae601b83fd1ce14ad695a92b78f8244c295acc1720323472959c42923414ac62999256a55f10dc1f249978f7e397c3e08769132d44ae2f290eda36a445a3afc75f0ed5433621291a0a12f10948f45003807a42527d4c03b1f513ec638c88250d1d3dfe21c8f7e9d0b046c8664e399dea1c8c3a390ce9c6f046c84b4e2f8c12369a6ebd07f0e65369e21b83ed08b535be033800b0389248623c84d91ec5234e21385e5089104061fc8dd6808f3474023816302020fbc7178845884644aa409c23321d9040668e8029008e058c4098e2f11a637e404387251cbe1cb4389822f03622114111821f05f608cc8bf8d6f085200f404887870e16054408084ab014a045c6d348d38052021c2b4803907a6107c34f8c170f82248449485b1238d204e02381631a3a204c11788e69027108c1df8569007224841e9841f1c6e1a7c49485b1238e204c80187c0808f34741fc88d31c5e011c6fc8dd78ad23ec2023c41b07f239f471c842d008600a4043872d0e4a3b9472f804708b6178430485b51c26156474281f71d220f4c6b78233002e1182023c43b1ade011c84a8dd691a70fe420d843708b618248b68e13255e162c2c18fb11bf208c446952af886e4ab61f18ae120b5180e3018e62a5570efc256842b0f0d4aa62ac83cea54f010c3d15141a2821ca2952d1151ee945e62928865027611dc8a8508b806e0fc41e84c1d8ed2087a60dc4330121101638e87692115011e68e80471c6e106c25684331cfa38e460d86091c26101422c84371c5e0efc87a8e84880b306c0238e37083612b473e8e390a1e1014717916d08e646a260dc41b1cfa38e40238e3708b610dc2028e2e808f34741fc802f183630740bf92a30bc218242fd8e131c7208f404384350e5a1c947728ef70e4e397c8d5926f04ea3fd4741809522f20d7c02352a38a76117a2e0c03d24ca3a0a202c48300920efc21a84ad0a221ef420287b30e761f7c3d4850707c2170404952a188ca122294fc41b009e3fac01b83fb2336066403b50c5895a431294ec60307f6106c73148d383ee234a94dc03107f645d42ac80870e5a4a5e77287610e2616d40d8911304d6087a41bc15d2151177641b864c8baf177420885d682f34a5c0bc90d68f4710ac3d145d38d6e3a941b983528b9f173c2e98418a53319a43474eb581063ad28adc2df0c621b748ad52978c620a92378c6f105e639d294ac78b05214a4e10681d4a52319a4148528f86fa1ada946c3750bb5476e07a91daa23700cc88d43618cca0d843be87170f3e20b41c985170d1d4a2e7448220a46b1a3c3f2881aa15310d48548816808f011c3d04e519ca2071a427c4b3246a213c04452898d2e13ba023c045008e1e12943c371076d4a1607a8e98855b0bbc31f82aca507180c8c152818c923aba93fc7ed0b6d49f67628066a4f7003404952798bda113a93bc73b0fc549d617a82d4a4e70d0c1dc50fd812a43f413a5271826a0222937c27305be09d2936c525089549ae0d88e768d331a643165269821e0284183825ca4cf016c0125261833608f49305265a2821cd28f1c43323c5498e40f9261a1fa09ca92fc52d089549761c0834e9cd704c473551978076465a922c0432489496e21f805b1ff60f940a8847f0a1149169228810a4b30bb4155525781be061a92ac1b90049494e0d885c51006087a196c533088906060c0832ca4a311dc252524f84aa45fa926cfab089d492e3e587c2a09341240345249807a3eca7c6c0171f19200e3b78802a48f205c7348864a48b445403552439022423e84787c2a4830d743b9501d809e118238dc71b1cbe407291fc23d1d1b3a340444f1d874e3c7291dc403002248ec17f874f247b1c4c111523b85fe04ac085416581560594088523985d60aaa91bc05b200d48d6094810689a7134c919ce8701113fde04e8e9502a208cc7fb5231a31a2192917c1951ff5471628991c4a45b00dc1ea522b8d1a3bfa914c2ed01e1489e0ef85738a9a15ca912c4270bca112a911c53301c647da7d8c41b1f610aa62138448836f07540e981b7055218b23a6c2ff080a1e243a687131f1138ce0278e331fd543867e6804921c21ec2910c043090641441ee521f8266022a90ec5f32437112c3f685b4a2bf106c1f683ce8ae3457c2b8521980860f7a90bc6830b6548561c680b2a4271194908c0d30915483e0b38ffaa41b106c1f683d09ddf033c777520b89a6414e82987d8a41302b423851ff8a66038c8ff844e844b0bec1198224a1df43bc111520787de3ec2902c02923ed480e35385c293c700f483649858546271a226c531089902ce29a818e8163278c4c280b301613b36766808495533f6488a844c8163)) (q (ReplayFast.packedGroup 6 0x10d482442018416080416a52af82d20c1c9be43f580aa0fd4957540383822982a00c0ad022907b600487a2838707ac0f682d480cb070c004806501713aee15f94008de33aec37881aca8030af4132461b8c3604429ffc48327fb146c3538aec97232e345c8862ca247108c891463b88be4fd420e85391cfa18ec7df5393885247949c98090a7f71f048f453f988664122409d1c30bc2204a9c9c50f2725204e57188131ff14fde17b80ee889b4f543f6844ca58f4b1c0c252d1982e4b429fac6570ca6169a9f9c295053207429ecc3a927b14fc62f18924a7df015c1b89368850b085c142536991ea4da273ace750cc618f427853ed933e0a229b4c1d7052a4da29f5c72320154fa6113814520ee1a8a9f3c1b104454f967548084836b01640da53e3824e041617f8223001e04129f0c3a9050524d67d588d286631a241c5833092231a9448886c90d9e24d2889c75f22253d261d986071e914eb69d68f48a7bf059c08b53dd8b5e10629edd0c70f7d4f66107860705154f5e341834ea7ab1a249d75135844e44d29e9c7c711a53c361d38f0ca7a34ec40b153cf8d4e146c56d53cd8af240f457085d51d72122c31186b4a7973a9408b53c98d0e4eba82cc4b720b240029e3c05507d14f16311869aa78717bc8e145b38bc616ca9e0c53b083a13ba9dfc13902c5412601e9048a77b19542eb53bb824234ea941c43925054ee6207840908b54ede2f193b0a76b17bc9d344918f4e12429d9c7e7244d4ec63448f0ea75f178c2db53ad850a0e9c1175395874e4e529d5c1191dd14ea632986550e0d4e9e2149102a74b06b406581a88d5b182c9cc42538c0e10f42bc86ad15c2094c10b53a38bca16da9d0c5e50b694e7e1198282a73b09144c946ad8c0e1ab29cdd071022d4e6629f845e9327264c04353978e6a1eac7e65395844e0a2a915c13f24551ab621e8579200e169c570805f0cc20b54129c2530d5a175a9c9c151034d4e4615f80f0a373107429c91b8a71f016c1f24fa58d0e3e927e5c6051f954e3625f814509dd3dce20e85391ee54e2e2f78f2c9fa717947e953898242431c7ed471f83ee1c7c8b4538790ae37ea9c2c431262d20ae28e882a9e37003c0d78f1aa707145c8135381809e3992108c04f042242129bfc22b11d54df60a193128f6f0db419b87b69ba7050c25f8dd2a6f704ec9bcc6871dfd4dde21592e4a213442473753719f8a408a569c11d15a64dc29bac7f51ea645a2969c5f125a54dce25f8116a6e3047485a536f884e17129b6c56d0b894dae0a384eca6d30ba416a53678456239a732c0351cc94d9602d843f07ce45fc0f791a2a6c7038409280baa6c30bfc8c3535f85f64d763418350a6b714f430651178a4a4cdc2f28427222d4d6688887a2a6af1ea43d153558f8243324f9c9f31cba01f29a9c4b70f661fe28abc68d22ad1b9e3738260a6a3059c8cc534f8f86471a9a6c6970e11084601a80e904214d2e1b7825c9ebb179c7ae5349885a1e1a9a3c3872633037c98c531d98fe4c749745345922624fc9a1c3730d6d0c4e33e8312a68317e42a5533f8ada0f9a99ec1f303ad4cee2bc83eaa6731c6440c45df8d4a177a99bc4b32369434e16690d2a66b02ac0125333871a14dc0c65331852a0a640eb532f85462982996c5f525a508de16882bf01dd08d611a82370e194cae119903e9057120c98b474d90561a3a196c5e5084e0cb2095c4b302561d32994c37504b94c9e0a889f4a5eb10fc97a5325846645fa3e8c18f0fa2135a991c5e71eb51e663cc87f49adf3b146b75321801e030298fc0cb01561a8a98ec4b720b14c6e0558116a63304bc0c741b58af606d23a4c0db1d0a046c0548748a62f055c25b8508a62b12dc82c8e848f1b1e343865313897e044a988d0d10831468e7fd91a322fd4c3e0a28112a61b08ec2e2530b82a2408a984c38d04ed4c1e3dd87eaa60b020402780351e014c0e12880a106e20a1a980c121025a04ec6c65077803241da97fc2950532076297ec1cd25f7007c08b52f9874e0d5a397c0590e5d4bde02d8ffb02d61cba97ac6570cb2016c1f54dd382ce044a2f4c13b0272374a226c4270bd21132979c427084632da978c16d042d440e8818448a5df109c2118ddca5db04d46d052eb885a19ca974ce8518fd4b9e21292e5896e1e1a971c0db1f66002405c5135841644d2970c29b052e045296fc14302ce1a8c00f809c8423084403a5071898641c296ec7c123894b6e3b787c8a47746340424fd3810e109c7e95135854e074a82eceed20b923d632b91348e8310c43a046c18d4e23d21b0c6c106c1153e30e854ea0cb00c4832516b886645aa68bc42f1a2d3d3608d8f4c8ba73adc2e9515b84de456a80bc429202d42a612290a8909f04a4427522188564882870c42f21c1480e2189202a10f12dc84351d5824247528b1c42722c53fd62f38ff49ce30ffc738429380560a4a0bcc2dd02f1004e009923a9f9b10bc7e6521f8052487a8b6c41b22d9462620d8da6a2f714f48bd518186ca460276fc4412311264617689909d7f033c75f45638b56158a4a2c6591dbd250e3538919928624643698944855f0abc0e94837848a20da96cc43707ea116a96bc4bf028613ba96ac19923314b4e1c68274a5a31f04967c53323c94b362f385c4a597084c03e52c9895a1422963c151022d4b1633e85aea587) (ReplayFast.packedGroup 6 0x1cac3ea8951197611dc29484d1080651524a8d423009632cc77887251cb6016c21f83ef07ce15dc9c785bd262a326406f945102c6508c04092e9097e46144a28145258a0452149c47d1dc5056602585bd0102056468f83ef087e016c9c783e70aee0a4c08c81310236349c672841f097e46142d786710cfa13c408a80ab20b50a4e0ac80db0525218e31185ae85270a4c69394230a3a10c425680ed0a86217c86091948527508c2de804b1a3e10fc02d808107de4e3c28e83e70aee11fc5b28b67086203b44a2829310c6061c3aa87530e961ee474285090a1a339425586a5230a0be4962811685f3181c20f805b087e0fbc1f3857d271e05c47e280d3042e19841d7848b21e60be4380861700721a5c1594863887e02040a8815719ca12fc08b92c523090a4e2de8d2b0a921aa435389aa82b34ce4a1180ed00963bc439587d50eb21c9472d812d01b616f41338f5f1d0a3e4c28e91951e6236a471d934f0c0e05644318951134a1e1c0a284e50a06058c4d689af063a40944c14159825a3bc439587591e623e4c1af87250a3a05642de8f5f184a1ca47bd82930f963b1401580db20da01bc9718009001a01043c392850a0250a48ad84a6a7b315842b39128a69f147471f85490716253c9a6c14502c54ce61f780db2846426a98ec5171c914c562b49216a53707049d05285831e061c16f835f1cd9490e0a88f9292973b943e3926c8e8713cc96e47218f82234a0f6c0432485013601d83dc809701340f6804b0e42083c5b28cf316ce00e42b491ef08f21d0c08c812f0236058c6728227036e0c2c25f907702291d0e01c91ef08f2508c0768c5919e6036c1ec84890a3a120c4a684e113311c8602681ed1a4e012c2b48cf30262083ca118c5901b603b423b8721044e058c0a7868d12964a144a9472188ee04c401580db03a60a7406187430e42076a0f6c04b009a0efca1190f1191a00e42b4812d005e022c39287290f4e3dec94d91ef08e6037c0f680baa537508ca2952178072107c1e950f180863ece07091f0809b43c44d0804b1f66508c2f2842d0a66037c22287c11e8201348b18c5a809b10b42f284450f861f2c2b48039009a47ba8b1c13123293ece8788189808606247d950f19342508c25c8c4e9fa30c2c08b49a1805e3f4a4cdc22727b11c360148fd28e170ea49a6404ba846012c3858dbd193242dc680470b885a508c25c8c871f5631420aac559242d012e02584b902a915be8b187ed279112e60218330870b4d3c95343319fb2062688a88d282ab0624679804b008605547e88de082ab0624025802d01c2508c0768cf302aa0cc41c28de487bf02a483243858b7a120c353851b0a9226ac35489988663107c1df86970c0e0cc423c838507920f642418489133626742d889a0870b0f64244848313150cc634b8df92712362a0aac02d01c2508c0768cf302c605549db86071bc90aae0ab8e85096e4c52150c12f05461a2419841bf8d0637e20c4d0f10095055615183d90b7a0554117896482ab0acc32382ad05660aac17585a10c2a0afc2c0404b8312508c0258385189e2c2c5878c5b0a5a04c42f28033085a037c23b84450f821efc3e18f410e7e1e9c3e584d709a202ec06184a90d161a1434384af00120a841ef864b0ade4ce2025d423083e0e14627929b284610b42f28533088a1f0c3e587c11d82037c62a8b0f161613149d18683009631346fc804d88e64672025c42d0bca14cc22287c11d824e842ae855b27461f243ad873f0f7e037c01983bf023602a48da80b90cce12e415081bf1f621fdc385804d00960554386529b8bca10b4299929b088a00249ac4385806210b42f291028313508c6468c59025a10b41df945501da515c98e816282ab0e140aa8188a8af3bc43948f7b0e4a1e9c06f81ed28515156a118c5928a732347788725218a32ea97dc1b1207e088c11982fb25f6028a98ec0df077e0f6498e81450906253465689450d45514677887291ef604b401882a32852030c00784731ca2513e2ac91dea89b448c0435259885a120c95386a70f5a1f7c28348e391c6496444b544b85fe4f9a848c3bf095a1ed63da92a68f3300b484845b38d0e16ca198c3310f3216eaa24d0c50f9d511e4a39259138d48862569220a88b1a5c6fc54438d4e2a42719d29f1c6541aea14906b04454a6e29980df088a4a6ca145317a62e3a12753c4b71d4e20fa8f6cef1182e1f048f654419de250fe60b87c1212d506e09d886528361caaa1ec0371e0150ee2078116a87343143925437885a1a9c28d84830a1950d609394338062022aa18c543123d50be0189388a85b1f1c79d5317a62e1f8e3a887e2a7f74fec0434e33806e0fec719534f8f564d3aa15c5e5084e00c48815429806604bca134a9394ca286c0e08a92a84f0a8c05c5425819e123aa11c04f25710fde1d9860707ed508656d86a9159d507e15181c6a7f7305c9fd4fab9f5647a2728c13905463944045541d8fda4e82a0dc7d5232950665a28b4305a9505e3538aeea7e700d49f953158e961f74285516188624c5229bc53722c1368e0908da2a82b0ecc29e81ac95bb2b344c784a115b9504e734903ea8231a5c9c646998d261a62a07c145263d503609681211b11502e19389d0a813463404349b1939e26c427d89cca80f0bc407748c5918222e436688c4a80b04e40908c7a8417)))) (q (q (q (ReplayFast.packedGroup 6 0x2efe1d5834e85531f1c154490da23e4352485c03b2071241e04082990536499a481c1431359240614b8295074e089c1a648f7921a242c190893685030a5c14d88f684cb099414040658016019247ec2970536059c47bc141021d18867a2827286c30a5c14a89068307144c658408f830643fc04781ed8be6471a0c1c08f04ce0d8416382c504ba060c4f2808f0be6060c5a38b0d22fe07b45af4361811e17cc0c18b4708820d848bf8e9516be013c0f68b0c86c3023c2f98267168e0a5c14a823306c218845a6822b207e3a243f587750b6e3e8c13a868324ba2d6a310c08f0306020416282bb0c420b2414d803903d645cc02d8b5e86c30a6414a87c10f8e3b043b48ef70b6a40fc1398559169a07cc01c81d68307023c0c1836104722cf21b0c36116fe23dc3e08c170112467c08c92c516f523de04783610be63cec5bf46e990222e321b0c08f0472060e04785f303063bdc3e3844f0a421dd472f8777182e2d1c80b8b7e8307023c13382c7058a096c47f88e1045a0b2413a827303e60d8437488f7265a14b40c18c4521b605ca47bc08f04ce0b1c162825b11c208ac14c8295168e2dfc5ec84290dbe264c48080270b1e075a374c08f11ee0e343748b7e91ef023c5d086e98852265c22543618886023c13382c7058a096c14a88f711c208b418b822b037623fc93782750bf2183435d817912021bbc37486f91206241447e863706c20a925c8c23b1721060e13a8183119101ce11d8c4280e301cc0388024972308e45ce49e5810227923b2c0f30ec9232e1928a28918f395c81f47c58be649123b2c0e3112914de11c88f884af2cd40fb8bec81d71c44111408f97821f145df808f167a023c314862b0c32189407582571722108c1df82c505920a5c14d85370e4a1e1c25592e516f605ec08b453781d6022408e88ca84af015401b943d07e23c0c0418b3d1dd62dec2ac811d01121cb477293a110ae2e72075c08f167a2c4c01480870e523b14075842708462e745c68fa90f4903ae589906d239600ec0148087182e1f0415d82c90f4a2e7407585e50a6e036c45486071741023e2148257011e054c08e92cf0f821d943df408f84ae023c4639223162d231e12b8429258a046477887250e56397c3ac9095001a231c68bc1512561023e12b808f0e4a232e46592c502320222465d169174e49541138f291759210e14b829b26e5023e72f90950076002c74482c5059250f40418173043e023c42148c7852e0a6c08b84ab0f0d21ce0d8885d8066507a12bc85d08522d0c9708083258a046412b8753256121c608d92b090bb0b1416480f702e6054c14b885d16b60bfc465485d8236217416282c901ee05cc437c1531161217616282c901ee05cc0a982bb10ba231c8da8b0c90bb0aec164829510de14cc4398eb510e203bc05a885c918f231c1138b4d036200cc68b8b5f00aa50f2463c153118d095e72f8256a5c3057459e425784ae0244586803b28794b1616282c9052e0a6c0bd810ea5374b4477852238052488a5e1c7bf23412efe3e28b7f17822d1c94d803704323e645df91690e5a1c9438987a71786205c5ea4bc390ae3f345e14f9985320a547cc529b97820a6414a929b177e00e42b4820f03ad4a6e5a38b1900521f145bf8bc1085206ec79087250e52305c4098e5f1d8a1f047fc8ae3238608cc0f985e1051208bc9e183a917b1204e01484290e4a1ca460b8e5f1d8a1f044095255841a4fca3e2cbc10f8a4952942c119027604845e889ad17454956a118b190c560b2424584250a32111c3df87a7254e2f0c8f3c3ef23f9458e0968ef10e5a1cac29980df0e261d640c381512656408a483c2a305fe241a3e2cbc108860b1416487c502ee40a47fd916302ae2ef40258baea2c73fec8b1942305760b248dac0eb01b6224a8b1d423166a012c59247c597821f148da90cd0f823d048b147c5a8460a5c14d84bf135a045c08c81510a4210947668b0d01b6061c3ac87c5212d3b360178ecca36b2f04a118b330a42110c15d82c901b603ac2a188a4978346d45e0503785320a6c81b51b5a8822d52847c4230086423c88c515b88ee479a4f2c04f2879277e4f2832113bd436e0a289aca18313844d64f318c6e4a624d6c4bf25c1263602d843f01024e3c1f389450afa49524c1d1691caa4e82196c11d065924d600691b4865b396c8638011216905663418f0e82ab012ca11815902aa0cb449a8c56865b012c0aa8159126a00ac06d8b5d16c21794a1182670a423cec3e087c31d821cfc3a58ec50f963a1467180ed066201bc004800d09e6348420f832d025e34544c186bb0d2e37e423980bf09524a6c0bc49838b7a34942a486a7271a3adc4d5432d8bca3cec198803f0082036c3e18ec500de1f243ad87c10e7e3b04290802b25c64a6c94242f987de4c520aac15502b2508c07689350a66037c17c8c5b0a8604c44c142f9a84605540ac893501da508c19687c10e963a1462687c70e4e2c3402d843f25ea179421383ef07ce15b42e186a50d4e3fec17c8c5e82ab056406d805b087e1794a1183ef271e0f9c2b68533244a26b43e087c702323b04393936f0466408c06980ed091611ac23281550a8626320aac41f09e205548ef49ad8bca48943e387c90eb61c9c0c3932726dd260e8ca885f2891254686d80ba8807416c2784159a846056462c812d1de2) (ReplayFast.packedGroup 6 0x3b14096802f216e411c70d8d671a2e3fea8a4d14907f60fb465490171c3545268088a5f1c4a3734689812d1952036c77887251cb63a146cf905f828a4262808cdcd1a2604b401b8ebd1c663eec2c38d6701be386c02490a694bf11dc6e68d13025a297c7108ef10a5a454252fc4c51b9a344c096823f1952036c52f423f8836344c6e6803707f638cc11f83d09d630fbc70d4c05a02202ea600d41d24492c060988ce089af010c8a4423f9ace3894432872b0faa1d643948f7b0e4a397c0178473026230146008f8101be14a400480a7018646dc26b8187031e10040ad832705b2024c1c887a1047e1e1257ec0a9024602ea569c0a915a50966024911a839b09640e64a95898613041e54a9188d2119c08a4a5fa29e1ca4511cec51ef6433a192c32514ee0cac52f432586520c945344807900e17da1ccd1c105210e561be905e856b0e6415a83948d0310ec22b4411881e10443404a019d62435a4ffc35d06b6288a4fec9fd151a27fc2828a9493fb2a444fe84f914012a4627d84fd15211afe35f8afd16022b1a2c3c05507e200dc82680791d3a161c9e35377a12e447c84a525da12a447c79d4e7b805a39ea798c03724b91afe35286be84070c8479841b5840606d2942c3bf26ed1d26015874890eb4bd443a50eb877e43aa7fac4351fe93fde09692849f3300e47cc4e3182664a120f4c9e503d103460688e309793023c5e4492188623fda26ec4dd1241433e01590ce836f4cc40db4df7803237da868c41521a14e3e33b8418a4fb07dc01491691ca61ca4005927ca6df037c8535359883639f28d3c529234d4d3e3049188a15711dc7cd90ab26c53e6e2928f9aa69300dc2b4821307aa074c82b8f16a67300ac29280e123ed4cb62148f029f5314647d452518a224942981c4331cbe1e1c00690949dbf110404f8edf20b94bde2f2936ea59b10c49665085877e4d2277ec04f1dfa4212819c3f100aa084c2b48f1722ea48b42039032a5c7164c4925063805a418a891c02922452b9e0fb8ae6a59f08f48b8500b88924454805425387de094a958c5f3274d0a16127805704aa17f49818284a4ef00a488152678852207a3e2c1f70f894526211914899c300ac29280e119c13dae7b58e6e9d873b0c806525d87f63af421b8bee9db310e476c4e7d87fe39f275cceb904b5495e20d83f91cf9488e1c68046a3cb014c028807d27ee3efa8e5c43b0c12106c1d146158c4e185423e51b587f23dfa8cfc43707da1d9a797c4391e5d44a629d841d07f2466a86ec43521b902ce1c680e3016543ce20e8083097e10dc20c803700aa44a487983e50cfa02ac0698116a2cf017405583e501a61a8a894c3ed083a0f4c90686450aa244a2565c1a5159606a289dc43b25bd44461ff90b18c0a4e62820c01920812b2668985e71a6123b647788f30b6223b2562c1e51cb9134e09d84d28d9b006400f80788037008400d80788d8b236412e437b86de0dec0d546bf8d7e2bf45808ac48d7f1b1436686bf15912c0636e86c916012b1636286bd15892c063698b00a14b0b24315848aa0d3147492b50518262429281cc16120963964872501780864a9c3d887231fb13f96976813520d21f640008f5322993ea69ac84469ee33dc47424fa38f863b149004f8981be3c7e0968eab9d563bc2781c519088e3b268888fcc9d6b024c93b85069c7308e44c94ce188ee38e260dce5f1d052fbe02a83e70b0e01e25e0c5e71f592e2600b83d095f7265c22445cb8b96398a565c2f101e12b0621391a08dc302243968ee50b711b6e219848320a222ea365c6db0d962af43668afa8d971b2c3708aca8db71b7436d86c515812e0e06580cd01392c8668c812519c12c1635e89169223244449c490185a24e4246ec5ef008d236674a837b0139235601a90b100f521d621f92f688db11b406880ae88bb10ec22e4813807a306a3a8c63d0cc5127e46e88d904da235207dc7510ede3e2207cc031274d031e8b38e1280d301a406380f901f617bc5718bee81f743fc8e140f997422e0c2f780f90fe62e2207cc08f0c4a186414b8295074e240411381470d360d3a063c069018e2b8c5c140c7818e03e43e08ae3011e2e9c4818bc081f30a6c60b849f010e2e9c0138812818f023c21480c70e6603e439687250e26396c0b08091012a4f8c004803d0466213c7a48b3315b22c8207cc429018e1ccc0438089000a0004003809101f203ec43a822295c700e4409c20f1f31127e60b8429010e022400381191fc9031e60b8087000e44ea034ccb10bc217bc063806883eb030424f80b8818f00c40438c170f82479439687130376023c81f8233018e07d457183a7045e204a571c031010e1cb43898c170f82479421487251cbe40fc119808f0376031c0fa8ed3007a02440a887291d8a2b8c0f980d527260a0c1178147050247942929087177107d604781b104462ce42928b3312062b6458b82ff1641031e10c93ac80d332c42f785e10376023c5d083b3036201a458982191e920a2c119822f043e2b643898b9b0e5a2192034ccb10bca2e740d88b050062099c14682c922d21cb439287290e261e9c762903f044608cc1b184251d6a472c5c68ec907ba01a40fc81f5018e1dca75ac3ef207a1e9478f801720b60f42658d169188b305c3e091c69887016c21f83e697d71d2c0834bd9800a39da5e0d0cd17d5)) (q (ReplayFast.packedGroup 6 0x1bec37e83b5052e0a544b18a29145a28bc19189bb094606744b0496386420cac51a8a37137a067425189629cd70a5c14a8a2b064228ca72cc297052a0c741938a289c230d9c3064e0d93ca2e526d1ce57239930c62ac8ebc983b172c2da4ba1920e00e45ed4b8d884a440a581d0b904e52bee01c93308b971fd47a9901884b30efc217825887bb106c1f685ca86cf17842fe85fb06ce17e41ee446388522bea1eec3dd08c62fe45b28b2d172a00a42198e3888c7118c5bb8b55167a2c3401e92671cbe1efc9c5446388c62e1458f842924ed118e581846300523c8460b87c122e64ac45c6446396262c94024846296071e9401d84631e42305c3e0927708524e2c5d04463962610a411c881f1c721ccc0028c1c87bb16f479e83dd16ca308c8788b2c87bb0a346188b5f16062c341df84230086031c40887c10f7e443c76087690f661e9c2b8854d0b6e199c1ee87e70c66118c3fb4c319b4630c45928dc3805e4412618cf21182e1f048b9938b1861368e5fa9107163d0d9e1b3893184263e62374c52b206a1fb48d9436790ae17ec2fe85e1006e0d9c5fc8c2317ca27941728b9486cf0d9c3748081009e3c02374d019182e1f048e186e8918f14c40c8436796aa2d7c5a689e5167a0b9611c88c7106107f63d2801707de40f420585ad07a20f4c23283ca818b45c449892450f7e07741728e5f03fa02443b18367018a1e0a081c76903621ecc00a81030445365e652813b18a514162828dc89abb0dcc35a4bf3a6022fcc673811b19e9344e2f885ef1c3934263438d12993f187c23e4bf382623ab2590c12519bd233601788cc926310a4805436f86de07aa419c6bd10651036206841709e11cbe169872e91a3016404e48cd8276219484480c2873319a41cc92988def1bdc1dc45058a2e144c6e344fb897e13a227cc50509f6234427c88cc89f713ec27e893093db0dc40bb47818f0227b409d8da293db1e0459049b799ee012c6784939886a4e72467c40707cd081e21b82068a0b24e44968505119d237646e8162936b053c9b981488f0304e40918780936726cc4da89ed0a0a27da4dac4fd09f627c24d9c9b5136613e44db482f80b247720f3c059049a026a0f1c1e703c50da6335882f04760da236dc02b08ee4d8a1bacbf3193e342436d8163084a365c70880290a3203848fb8ecd06ea357236dc6db1b86365c708919f1c1a2fcc80b8c9e9b2f506c6844bf387fa2fc4109807d006a40025f8c23111cd0dd61ba81211b2d1b6e68486db2882058a36dcd090db6383485b8c9f1c66396236dce6b1b2e1b6c708817f17e62fc41f690f3214139ae74281571a12047439bce5b0ea641a236dc737193e40440b186db1e62383236dcf4f1aba057428b84ad0db51cde7a78d5d02ba145c80187370eb239aa7a7d01102c610ec2568f4f1a1204d48238c9f229e1cac3ea8fa5008e181420d845aa08f404471981629e9f40440b18f4f07f6327a2e5c5cb26c917362e6825ca02345e468450019cca15a41098ee30042415c0eb4f87880246da60fc0431fad2b160ae90a7183e41a21bac519084a0dd41fe8c9f200a111c70687c1087e305c96f81bd025a370a1bac42506ea10fc7c3437597e62fc47069005193e013ca208dc31ba6059c9a8809b20821b341ba8ac49f0f4b7c7d58dc28b97016c21b85cb22fd3d3e7a783ed1c193d3e07192a709061eb43e692509d6310ec8c14ea782ba4fe2730ce61212939668708d5c9c4f12fc4044e25a29e04d47c34e218852265c8d94e1b8ed21ecc6e6c23b1ffd2e0e220804f013e01dc03c88d9170649d20f1c1e30049154e2a980249b3f19dc3584d679af2485c6aa4c07a4a615b41f78c42980714b47a79118926f3fec04e8057091d0bce1798e74906b00b403348078aa606e2325c42b2121167e21d841888a3201c3254207887211442d4859f040e1602404c4370831193632685f7101220d23ecc06301e503ee07d87d888431f1c8d0423f82ce3caa0c8c19107fa08fc0c889371c4a00dc20f83d108f2373471092c1091214ec775845f0b1e126407487671c360efc210929f1ace344c6018c070b26416403c86cd1b3e3f740b491989b9b064401b823f1806301c2128dcd1c36389c77e8f031acd389e0c889371c4a373470d8483006e107c1e884790912110c713860d0bca2b426e6c9371c4a0644654c037083e0f442c38eea94bf0584753454ba32646520c8cd13126e38946e68479047e297c2a5841f0a76466c6b38ca91806064460390171a2e386c6cf8437097e050c0b2918521a2122c2aa83e29b9b08fc52f854b126e389420f853b2336359c654915d1a26367c68bd0011cb2478a52fce211952344c52f8fe71acd297e6548d1321e2386c49b8e250a9647f411f8945084a14649a88ecd0242367a49bd41b1a251f8e82587e3259122fe05484b3005642aa2a5cca91a2643c4758423f847e345c1fc8e20847f373406f9047006e08fc20f83d1202208fc2398a5f008e3734689812d005e388477885330e521cac7bd875901864c642a48327117e139c49b423f94be3734689812d1c4a053c29488bf047e152a823d0471b99297e6e68d13025a297c71291491c423bc43928e5b0a423a146cf81450a9222fa823d09d1951345e6898dcd1de2305c3e08d17195214cc1f884470846386a68bcd131b9a3bc439587590e52) (ReplayFast.packedGroup 6 0x10742cf84bf05923df40bb4369a50a1c921b2cb25077e10b4873432b96aa080c07e8367058e0b14195825d20390cae19585e1221a2c7a1adc3ed18850cae10189e501fa18140c885590bc22c7c014841b07f20f3c239937b27622ff41ba90db1752038405481211fdd0c8e7908e551cdd080e07e83f906ce0b141638263040623ea18fcc311cdd0c6e1ff88fa852708ac470420397222ffc1228b84832708f421a926281fb0b1c07e82bb0b2616740c9821d0c3218ac98a829283271864315883908fa48b207ec3670bc2064c10180fd063627945ce84290892265c5ce431b93ca234c3e08c170ed20c6a04ac4270fd61eec04a431b9f3240645a6881716790b7621380959cbe08f47fa8e83012a140c49a42af806a4cc2154c54d04af1f9c3f0855e81fb0d9c101819301fa3e6412b82a9005607dc7e98b4c85532c74a158b0c8407064c07e8203165a07dc154420384063832154cf9917c909c60248c1a84070d9c61e8193086a08f47cc8be50066264c5b2419d9dca0aa20c9c5e106ce18340c983170c4a186414a819d04062ff4350868d027a27747cc8a6e840726b45d48123062e2d540178eff0d0608b452e419d8bc20d9c5fc860d03260c5c5ff808f0c320aec14b8295023206745fe853d120608b45d48b5501523ba401785591dfe022c15786830e522f6c5378a071ef62a4c06086fb093a299a0cec68d0405064e5fc808f06ea2b641d58bfd032604640a08b55175212cc432872b0faa3e6a0c9cbff17f20a5c14a827081fb0d9c2f08297052a384435d80fd17fe2fe4047819306ea2b641d58bfd033a09c61a8868304074e8c3fa8f5310ca2d520cec375011e05fc583828d023205045aa8ba909662194774802f23aa1c9477f93370c6619a41e183c110f61fdc3cf82b48327384418b822d032503f670883670bc2067407e8203062e09c40dd823103270a5c14a8a1514260c641908193142d09c608c82711f322d32138c0890e5a3b9477b85b71cb209da101c20304e208ec7cc8bec84e3023c101827107560a5c14a81bb04762dcc115802f27ae3c3a138c23b1831080e10182711f322f7a138c203011e05fc35d82c7058a0eac12e8297052a289450889ff14420b641a58393144e1e8431b877f0549080e16382c5037609741158a1081fb03f414b829506363a7c0c9820306420c8c4dd4203852e0a54514832b137903f635d8297052a03f41018a33145226f437686fb0dea1bf451d8a37147228d4332863121ae133491a420381fa023c35d83670bc20c7c101835b076a0b741b1836504e21ddc3b4836914861bb452a4369a07e05e21adc5e10d061bd437285b710f6131c52342dd81fa0d9c047831f04061aec14b8295076a0d6c16e90d702f2206440d877d06d2285c522835109450da635d83670bc20eac3768c1906d2295c2518a1e86d30da49358f4504e10d6e35d83670bc2290c43e835b14a60eac37688250cd2306452a8369052209c48638774876b1bec37c85191481080e35d878f0f22207441690d704060d6e52186f506b5080e35d86fb0df20ed4520852504050d6e35d8a431386294c37e8203099a293a18fc29514560eac1ad40fd86ce0a5c14a838101fa0c7c1a8835b98320b1c162829504760974510431f8de6146451640fd8702023c0bf86bb0bc20b6418f835b07261e843ce879f0efe20743c587e521ae03f434186e50dde16dc43e8a55098f1fac973918081fb1aec1b382c7058a0aec1648297052a0d4460c8427098e305410189ad10fe27145d680fd2645131e263866909460a4409289b8898f21fc4e28a5326461be42638a50894718dc15281bb04510c7e1c0808f02fe0d9c16382c505760b2414b8295137a0c7c51c83510996306460a84270945132e14b808f0a7a146451a44a3852e21e42f084cd099246b218fc2d90d761b9437786ea833b384435d83670bc20a5c14a8c3d033a0e0418f84a302fe132c18d816315b20d4461b86e50dde16dc3f584fd05b2166c375ca3b146e28048bb459b85b20d6c1c987a1103a435c43e90c489fb0a5443b90c486370a5c14a84fd0636232a27ec297052a26ec18c89bc899704647848b64894706745e4838702c60e041b38c3d1c22178414b829509460d4434b86f3186e14a409889c089470464251431f833a0e041b38c3d1c22178414b82950d0639640b1835102320c7c251cbc905760b245b2923f172a27943b28b2c863f2b6461b941b16c90676708819d063e166c37d8a3c863f0c7c0b18367187a1aec2f086190c560a5c14a84a3145628cc43d8a430cd2435c40c881b0fca080c26284fd148e1bac52084cb08fa28fa27ec36904e243143ba44a38d760a541d586ed0dfa2f2446b829711be18dc86b881b0fca128c50a8a3b146a0d0c33289bd099a1a3a251c2030262128c1a185171435128e28b89c0863f058c35d8297052a0ed418f83ab0dda1bd45e48a57147228c450e8a530cd60d941a190d7138a206408d9294863f0ed40b186bb052e0a5450b8a2b14662914521869706961b9486b8c37137e291c40c81250cd60d9494a419d9c22067418f83b58df61bbc522431f9c22067418b86250c320a5c14a81931d3e291452186f30d422904273849d147d064e18b82c505760a5c14a86ed0dea1bf41da8a57147228c4528831f138a064c27e89fa833b0c5c16282bb1cd6))) (q (q (ReplayFast.packedGroup 6 0x1c4c9958b2d22fe308c0948bb302e642dc5e4412995c62f94396871326562cb40948bc90e523b140e3802922fe076c611412995c62f940e38b2d005201cc31282c5025230dc090836102c60e9c56c814718821ad4462412982e62ecc094808b0e5a1c94389903f046645fc9428c2282e7483c0b38903184640a461b83bf10ca50e461e411d833a04740e3817300d22cb45ca8ae317ca00a44818c370c4a186414a80870e4a397c40981510502058c350868d072501a603481c687270a8c1178a6886cf12b4289920a82e706740e38069172a05cc5d9434f81521b6a0b9cb2d1a2e071a08ec1c7011e2f245968b95023a00f408c817317660d3c39281bc869f397c72d8f4c82e7023c5ca8b2d17920b14164817b007a210c61b8e61229d04760478b9517920b1416492c5176605cc08e886e855f00a40188b1c853301cc8c4428b97362f446e88b3284070a5c14d93de838f071c5b283f9038e01cc5b2841b1cfe080c3148625058e0b1431582c92312180c22f8b5f091a2dcc2c086b90a762d1c0bd92e10515080e0e38b6500e60a5c14d820302a24ee408b91d28407071c5b2841b04060f4401b8b0d16d601cc8c4845f16be143c910428b8906282c50685bf1411080e315861908f9071e0e38b5f0406241c02d824f22fe00e45b9842504662d342f28c068407071c5af8ff3161a2cf41018b3d007a10a48e992650121080e01e8429011e240c5b582031e820a2c0a880911cbe1efc866428b811e240c5b584ad0a260a5c14d8281021e455c5ad4203811e240c9aa8b6a838f023c1df8423038e2d0c4818b6b219a12b488e41c7838e080c59e8037161a010c01c8b4d004e108c1df80a903621c54081870f0e661dac8ac80908407071c01b8b0d002e093c25c8b72838f108c1df808f15c6071c0408f0100762d341458b6b04062d0c0b390290a2612b48958b728517071c5718b4d01023c0401d808f058e0b1415d82c9120650640549423161a00b421183bf096e1c52101c423077e446a0e3cae307b20b1c1648b3d038e01840478049169a108c1df83d900e60b1c16282bb0c560b2414b829b07fa086424682030bde2ddc1d98f49051608cc0d8822f012e304c56c815109562dac08b84b32831080e039848315a1071e16382c505760b24780808328322cf402483bf22d506760ce81c7163e2fd40218202833b067414c8b84833b06745d04299838e2c7c01e820396aa06745ed8f9903e63c620e3c19d12622f6a0cecf1316aa06745fc82950062080c043872d1dca1d8438981c7280606745fc8031010e1cb477287610e26071c2ac8725040606ec16382bb05324e8c5ff82af043a2862157c83910ae2ff49558bf485331564039868311d9071e04781b1038e088c2dc85b5053217bc0c84299852e0a543418321177e0dd2101cbf907de0ff45fa944d163d06765aa817907f22e140d8819d0ab2080c5fe8619057618ac164847d08ee3eec01b8b1f01e203844b542038062421c7288ba921b60dd20cec3f9083606ec0398619058e0aec3158ebd079e2c7c10e87e90b5211f45ff91b90cc505e620d843b074601ce15780730532067430486070bc205e41018b6500e60674a1186090bc20a6430382af02f2080c5968be5005a31049e88073033a508c30485e10532181c157817904062cb45f2802d1846012c21683bf074e23f45d9834f25ca1fac3928392869f189430c8297052a0d3c1a681470d35080ea1183b5040505e6039819d058a18941b386070d660a5c14a83ef22fe310c13d827d04f216242c18a1914da29845388a85150629fc0e083190d9205e21dad423076a2ce43868b76876b0efca11856f076a2ccc3868b6a876b109c0479423058e0b1415d82c912060ed43869419096e147c87643b5961a2c74a178b16855f2b8c039420396be1c34592419d80e618240ce8b65033a2e54101829900e6178412282af17ca205c389872d22d10e4e14b8295011616dc117811926b90abe1069255055e089c2ac81630b6a1fac3fa8e891ea6087c110800505fe48ac0458bb3186e240c71843659faa3c82101c299033a080c5ca8b650fd22cb20cec365053201cc2f08069072615640ce93a087272d3401c8afb04fe4bfa1b2c07300d2178414c8073167a181c5bb907f1e650a661b3836505322cd21b2c367040630f403985e116e63c843968c170e261f044088c2d00d20cae483917f007208cc81f8bec85330d9c1018c3d00e627940348b728407182403940fd8e824c1c9e44073840603f41628367058e097480e832b087617848d184610142005c0a88393076a12741b28b3300e63c843968ee51dee16d42ac829886cb12cc094820301fa0b141b382c704ba407419584a306ca2cd2251c32b01fa0d9c2f080291e423c3c396884f0d0e1c4c0078e770c0a311a24ec0fd06ce0cac5b98b5f16d610b41df84b326461a1c25143b586ce080c19580fd058a0b1c12e901d234610ec0508393076a118400b85e10c4a12745b9823b0d72241435384a38c0a2dda24ec2c72346127459a8b3316322c9493883bf2871127616391a3058a0974790872d0e4a3b9477b85b50ab20a64039823b255630b214cc299052a2384139933d04550ed616382c505760b240b38bbd162e50645dc8baf086212b41df907c8727080c1628367058e097407e843b0142189431485af0102) (ReplayFast.packedGroup 6 0xa4632c865707c5033e3128621025a04840358139023218a4030863d27762edc0b18d99074e41bc6d882911b22089c107899b1e1a36cc128824d054e0d3477682d51b52068c06785d30906510a148cbb720de36c45da8bb101c200bc0d8834d1b520efc021842d254e1ea43d882910e4607e403642918ed21ecc00a8223043e19b40538363052209043c6434d883e41bc040843f10ea0fbc2ab82c1188647f420c857721ee100a153c3a7044e0a9c1a692f90d260c5231ec625025a0484035853b0c5218f469a863f8c120fe422f463d8c4a04b4090912900d518c623984a88c533ecc3128621025a048403581190076010c31493bb1b5245f411982f90f4a36446d881f70bce3a42314c043005e021c3968ee5083a14ec1fc919b1efe2df45bd8d391a7e155c8a191aa8c4b1884090813b005e36bc3128d9b01c2021c3948ec51da634f492b81011b6a364c2f381f71d22465c0334625827618840908daf0c12048409d86211b5e462480b8daa8aaf107c25d84bd07960f3c23d840f082a3f0c2bb855700420f9a310c02f010e186660b92b68c073f0c2dfc4791ea246122cfc2c1057a05ea2cec59d14ee1af453a459d8d921b0c54c459b953a29e43698a9a8b13164c03c457f895a1a1c84644638be6118a2afc6711e6d0dc61b8817a89fb4d440b3801f0135137625684312271136e20d83ce869f0d3c7bd87d323291336016914a899717f410c8fdf0239131e2148245132600140008da3043d128e23992a8893b39bc3f587f51cbe3d4c7418001010d0a660fb8298891b07f480944139f0646ca1dbd1e302c212dc0548beb0e650ed60a2914480bf017c2bf83e6852f110414d406b80d636140808d8b076e31d41da8d8908460a5c02182ba852f0a5c2f98d86876f01ac6c28cdb052e361c08083fd262a362c5f985f3188a02221dac3b500d640cc6c243b580d6361466d810118ea3c8460b87c10052362c1f782971b0e17cc46993a71b1e48dc69943a38c4249aa1c9c7c10ed249aa1c7c4ad20861a1c28a836da26e1fc214cc5e724c101ae0358cda80bb0fbc803903d00ba416a035c2971b0e00c414c8c751e4207dc3948ec506da363c0358fc700761e946c4436d852e361c14c8c751e420bbe396871324d50a661778d8f07fa0a62177c031052e361c42b8d8905de362c2f9910485df215c6c482971b0e38cc1728d32853300c414b8d870532362c8b4872d182e3b943e08e6f24f2156441c85251b190a6601b82971b0e0a042ac9108852f0a5c6c5829918ea0ff41778d85284634cc2148cdb0062021c3968ee506da20e42ac93a11b1e215c7818d8886db0a6463a94231a660a5c6c58cdb05de361401884291b1a1494767432ba39e03ba181c0d511990bbe66d829918ea0a5c6c591791b1a0b261fe9314858b04e476642998532336a15dcfd708910abe01e8330854b0ea4380429b89c2136c2738f22850b110414242998052021c60b82991a661c749004299852e362c01482991fa6363a14cc029010e0a6479e8d8885330a5c8918d8a852f0fe414b8c75269e2e9494e86090432479495c4297a69e36248788cda851b11ec26e428b8e4a1e9c7e6428188360fe41e9420997b2021a103c68d241506d612a81b5088217f4107824f01420a2400b802127dd065e0cb830484070dcc7d741e3876e4a1c1b68112838f18dc19382a4832b18f495d417d806e078c78b41798c7e3ee20b9c63f05de0ac2094c68d2745047608e805300a227ca08ec07700f2082472e410f8a36496207fc4350f79025e1228031132501860ce806100d3071c0878069005e00dc57183fd04322f9403e809701aa058c151813901161ca47bd80b90186003c23991b11ca1025e0e3810f00d22b8c5f2821907fa00bca118b9505760b2495c8ff300fa00ec61180ef077e10bc08e81b10466087c04b8c130ed60544387828101fe2eca034d42300d1047610c80732759043e01b807307f646247dd80730c320b1c15d862b043218ec23e4061821e06740bc806105922c4c1fc82c5214a0a645928483023a05f458b81611405047658981c70092120c08e8b191fee4dba08ed0a507f2189430c82c50c561ab4481925716721ad4599847d166a11dc3538ae480c3043c0ce83f902f2106c0e380730c52186416382bb05920a5c14d811d0d5a117c8c4845b2772198c29d80610826081c78083cd025204540ca8116825304a423b891a823b043c0ce8179023a071a094cb9b1a2e2ee208ec11d0252453c39587d508ee4bb2094c2c9058a05ec7fb828b108637445bd8f711f29047616482c502f62dfca0d8bd11086345c5d1410f833a071c57182af023a04a4047810f010e1cb4393820317c205cc7e98ba717da059c814420395c6016c21f917f07de093c1f38233052a2fb20b9c369010d043e0ce81c7023a04a457182af011e043c0b980870e5a1c4c393828d0406016c21f917f07de093c1f3823306560a562b692f6851b1c941df92e684070674047817f00e60a3414a8b090362021c39687250e2640fc111823306c60bfc1818c09074e4b9c144884907860f0442381f305b20e3c72987a10aba1e6a087c2970536080c0b3840f021e028408c823306c3504c0454173962e021c39687250e261e9c81f823322fe2ebc21283bf0f0e19cc27a8ece8253071c5968029010e2b8c5f281c70e5a)) (q (ReplayFast.packedGroup 6 0x4b2c00d801d23ea0bb4195434d87220a9c62789e1009e33b42f980371692108c04783fd0ad2084c1a6807b19ea035493687c10f861f2c4fd49e1884627824fdc52507fa48b423984a90e1e196c8e48cf893c333b42f984490f823b041fe822b0b6a27842ac883919e927862f9844915021f042fc8ec1206a33e21c8cced0be633dc4f08391199127ce1fe8e6493c30a9c62789f30ad2084c4f049f399da33ac2b28cf693c30a9c62783fd107233d4292922d08e6013c01b807b01aa120c3b249df8be6370a4e3c5131bd127163e08209982e1da410449c3902e3c1c9d1475f8ebe21ca4e0c5ed259d26fe86a911f11a526f69cb88308723403472f83908edb1f047a0876c9377397c3df92b29297252c7d649b98be61ecc8d2412b8be612b470d92dc8027004c09549b78ff24c322b2d26b0e264f4a1a6cfcf083e110404083d307a2159414bc297051a0d320dac569036915d6348837708f2008c7a8862d079615d24d6c4231f51266e32b93bc876f048c1db4997877e13cc3e04963a65a3322062c0430846179406288d292c312ec23c9208854f405c15349439fae45ca12bc54d04ae15c2498d1791b91246e0d890ef207d24462f98384920f45e467649058056135e29280e109ad23f609f8fc8854f33c41538dbb0c3245a241dc2451b46205a153ccf122f2376c678856901c200e48f7847300c603b423c8fcf083e2f1404782a71b8a20ec7908fe30e52305c6a38ec51ef61f0486791f3281a377425f84411ec50a9e07082a71fc6351a153c0390ad247bc23c8fcf083e2f14047808111fa37742208563051a0a5c15348fd8b7a110c38689b6874708ec0fb83a291f7405c68f42b18c920ac2476cf7b264123ae3228f9e91c3150c49946eb95d61b2457646c3956a2acc24b8ab081871b0c3648940817b179c37540038186000c05e48df845a25ba46bc3450459232e23c84ea8d6b3ebc9c786b4918b00bc067808a852b016c8bf843f04660a541f543398672415a408d01b0f510e463df881084db09b41c848bf8bca344243fc6530caa1c0243ec0331ca117361be85cc83cb508c0f246a1828e1a8243dc125117d20ae215882a904b1aec4124879805e4eda43bc569240d065e17881968dcf10ec8c7459d87f61672235c46b2421017e21e805e86e70dcc373406580020192437c43d2799213e0179388909300bc9bd4847a7ea3efa421c3fd269120962218ef2903f04c47c0415582fe05523fdc9030ff50bae0b0806a85630bac158426186fe09820e3c2d9038d207621786e4903712cc84248198c920aca3f3cec524910eee16083ba8fcb015481047e1a1c234823d0d0c909491e7e76491c68f2333940928d268f1b277c18c832713c10c962cd8047064a272ca0594468f1729f453d849715051db625981251f350246215804902ba0244851876c8df3403488f91f28bd317a409786f88eff10cc25690308efb4a9c9f587b08327179c0c9823d00023a3a3b2c423094a492c223471587de40f2387cec12069100e2018b211a1d1bf61c085e104de127a2f4c5e90df204f467a46fb8262343a37cc6f9025a04c468c46f98bd233ba37ac08300a24cd2285d07b0a150e461ae839083ff077c0ff46f3a166028a377c72d0e4a1c4c7ff87868ddb00c48f042df86ba077416f90ae8dd7066c11e84351f2d1b9611c8e39000a000410f8e57103d1b6e889926a83cb40740f28fea8d7f3b9c8b446658642271a2cec0371f75166e2ce859a8c43103c204845887eb06bc99e4379a6ea39ba18ac4bd0ce213c20b9c4292811033e08c812d024200bc03580cf07ea100c310940518fe05cc63c85190cc905ce0b986830d2e32142f78f0e82e70e9c18a835114d6089c0b98379190a17bc5c646b995e62bd43698aba86f314f43038708862b107c1d386b9190a14f435086070e0a12f41bc83148d730bec35d8ea50d7241e497c822718ee06c491e46b98bde0e9c35f85fd1286320a350c53d251118861fa862102421a846cc8403025a01ac017841f006e0ff44f485590d7244246d846b9976e2ecc42b8efd1b5241d469d46a182720fd43108163080604b4090806b074e2edc5d98119083e00dc1fe89e90d4201fc98a820507a215842b3899108f218b4184c30906a11a8601b841f07fa18a426f83d08ccb1094332454fa31a45a220bc41f211611e423d917500aa0fc401b840f082e12f414890370a9e18b2336c5f3220519960438ecb236518a620f803707fa27a41e885610ace11e47e1869909dd100e1fa8121027636bc3148d9b0be6100a314c13b024204b403580cf19020fd46d783fd17762ee4a118d3d006e132c2638db4880704ec09080cf19020fd46d7802f010e1cb43928c170e4e1f0420188111b55100e42b81e91b6a0b7469e43f58276100c09080cf19022eec5dc83fb1d7a00dc7dd80f50c2a1914316846507ea419c6d54403825a048403580cf0232100ca02862922523182314c02f011a10cc3148e3918f118f672f8787001a3a0a314c53b074e3c740d493a50c4b3b540784403883a04b4090806b0a7604e408c83ff222239f48cd8767081e20049e086f11d6e100c6db8da50a3623ac1a289108ba7120c28d86a72841100e1ff845f0c1201cc2018ebd08f215642b0849d06ea2eac34c44039a6e2df434993d91d79033e7f380ce869b11e4153cfc32621) (ReplayFast.packedGroup 6 0x13c203876c80ef108c29284470f863b1473d87c10ed249ac03b476d91b20472339c4230a4a280422346498c9211f203bc5f307b2317401b83fd0f3e335c02780770906509448e45f5889e34142f685f51a061be4665866d070a3142336c037009e0ff441c8589124917d668285ed084649b43d187be889f113c2fa866d12c606745ee91791be2211464a861f806e0ff430f466d8bea113c99689631aa1187e20f844101020f441e9847b0ac2180a30ed179193517d64ef844e8ae300bc33644afa2f2355a227d32d07b20e4c2278ccd00e24014629444f87b20e4c2278071095e16f421187c5161e2c2c241851923661f043df87a70ae112be4888c5080e31104040803707fa013c11f8f2b13ca3bf40b5809f00ee01e430e861f015e06e4038444f999612bc66a867319b217d4298844f0f821f0c7608ec51cf6312c3b2c3fd031620e2339c4af19aa332c2fc853d090614643398c4b07fa17cc56b4673884639ec8278672895f332c2118525088e1f0c7628e7b18960ff42f986e9095e33623adc6d7031d1d1e7d582968e4308ac540470f8e1e1f02333d3391a1d18c685d8e7a8b7f00ac75345a18882158e7e785630ad2180c1eb40eb836203aa2a6c4b7137112a617f8222890304f467044138a5a0a5a186c76d234108d6019912683f71a340234189845a210a002c297000a108c88c8997000b0a5c002830d19a900161c98189052e0014a118213009e343c2f9856907fa48b478b847301aa3ceca118d0f0f861f2c0fd8d2f0bf216a432d8533095107ee3e4875b0f8e3bdc969933302a208cc4f7400587260624211829718b600148f48569041e17f43df87c30f4e1f2c709856d1fd21684205865b1f0a14cc0718630800b316c5b48b6d08460efc68785f322e6031c3e087bf1d821da43d386730a66452c8ff8481090e00140fd921d0f6616dc10f82350a9a199c31987f684af1f0476085b50b6e1a2c3df87a70f821da412b8e1283130e4c14b841303121c8429685bf052e14b41c9908f0ad231741098765026220c468d822703a60a743a3483187fa15a491684730262108c3468c028ecb388468847218d56062666b81890036312a355c9bf1a5916fe4869224896320c468844138726108c1df8297096214b48478413244a43143df44138a5a31742b484ad07fa508c9168d1108e604c420944b187260a5c2218d2d02aa343c01c85690962316c1fe804f042648b403d847301aa1c84266c73f0ed239dc25ac0051e3512c622181551422343a1c9c29709620e4c355841f099a27ac01b83fd07a211cc1edc5330ec90e4e14b8533084612c41c984470f7e1ee43d3808f0102110420f85bf07b600dc1fe89e928460f442ac85610ace180c90e8b5887b7133422085330846111c3df87b90f4e1f043b485bd16162c3c241882b07b631342b684bf207e12d497d823318a605442fe850d0d4a175a2dfc41f16a24a9c4158c5119ba00dc1fe89e9097e0f442b385be93d7438462546aba1c2332a1c9c297096228344f590e1083e0a5c266853308860e4c0258c4b006e0ff424186aa8727107c14b84cd0a660e4c8e88c53006e0ff4355c6ab07a10e4e14b84230a660e4c22349eb93d626fc66549eb883e14cc50989eb18a1284e221815519f628462118533088e1f043b48bd9229528362118533088e1f0c3e58d05099a107c62e803707fa0f4423980df23391aae23986aa8ecb120c355c0df0ec91046314869906161524355841093d748943e08ec113d64e82505c53318011f1601687c4940f0a9c0c8838b06e926ee401874091cf26ec73348bf84560ff4473460f8bde1a1c50344f38be622fa258c4f321c20a5a257c5f9124904a676081290ed243ac9f3903f180212c425782430ab6157430747a38f4e341425687a289e70a5c2798297088633545058c5b2846343c2f983fd141a14cc1158a7d26822a02506c2971a5a340ca118d0f0be649ac389942c941713346814a09a7ee211a503d27f24bd2176007885c8e8f14b423b80df1dea1d1c0014a018f7e27fe1df90c48f4724d43d144f3884613cc8d747ff8d1a3cd2279c3bf09e515c61ed84b588460efc3d984b50ed23b042f98423077e48742db87b30ae2156c2ae8667181d1bfe1518002869b037c001430d80924dda153c38724450a5e1a68cf1054e322c14b94231a8e2f14047821913fe28042fe803707fa4c5420f88391b7600bc1e885670ac245a423c872d0c5a1c4c99593b51bbe1a443ff86ab0822175c843857b0b0a01ac37f8701061a13841d7899f263e46f2500c9ff069a33c41538c8b1bba0ff498a88391b7615644c149ff869a33c4a0d8dda86f316144f44297869a0a5c6a3842919e21b946e2429781020a9c1a68c8b178a023c01b83fd06f211044ff8ddb083e20e41e885670ac20a5a4ffc34d1b8a33c42928f87069a17cc9188cf086f30a9c1a68c8b07fa33c46e28ddd13fe376c98a88391b7615641bc49ff869a4bbc6e285f319e2149491849fb844e4f821a6c34d13e7108c017913292c700c42119132869b0d341538c4f2846258a498c7a907c10e461fe8219006e15a40ea922d03ae089c82b434d87220a9c644834d08460ff428c84470f82305c8b489311b7127864f992cb042615a402890fb23e924c698a89308723277c1a6cced069a118c664401b806e0ff42b4821313e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5c19242df84d20b7a2abc3ef0aad05f6029817c8e5f0b4439748f985a623e2484d41b1c75241621284331ae1067e0cf807c91f30b3c12d899a84d709ac47c46498c92121a47ac2971bb123b628f8e148307385468581831c2d1f1628f8d1e8dbb35846868d990866297a369c7c50a3e23b2368c6d30da21b5c36e89408da3245436889168f8b1f1498e8de491db148c28a8de091cf059c08845058a42141235ec93b127e1af449e461b8c360c1408848d39f42058a369c93d12761b4c48948bba01e4a3474d46b98d7222ec57c86dd157d22ee36b86d50da22af23c6c78d13b2277418e89da90e709a445940c39232030c5828914908b0dfc35a47e38c46122a3e5c929124e1af449541cd82e207323e4d071022119964e8866513911b263658e9715e61b2455d47c58a42271a3c1c67f06211db61bf916e8a831aec2a0476381c2481237cc4292342445457346c599a24ce469046ab884a144c3f144a581be1292336c50f0e09194e2cb87008ca3057487e464f8ab221ca318c2a30dda21f4476872889134a8424484bb09e11876185835087bf033c1ef45d9808618c22c0c75920d115d6052914685d705741754203881e080c2ed454d826a469a264c23924c512c616882bf00a602bc0f544499d7217621cbc0810bfa11041cb43db898e3302002c9f300090e5e20f826700c200e4107856911ea158a1c8d2d11e510d668a98f28865f08244db42579ef60a7400142118d120cba03bc56904263d9c0c440158d8a3a52002c00500ee00e42b491ef08e60f6c00a40c78102031620f80390b4100161ec801502fe001200ad005265a005406289ad0076093c95c8c4a818b4cb40638043018a250c66640c5818e031403b841f007200540408c1f22e606745ac85a0818f031403b80c70592312a063c077018e4c1458640c7802a110406283d9052e01dc21183bf018e084411f8b590a9a2d12063c081083e00e458885a0818b031402189051286343a062d32d002a0f6414b8077077e031c06285f30e8507fe24d8926818f06745ac8ccd0422314a062cb6f16d633541088c5a802b0f6414b8077018a031c10781ff04ae0d6462e804900ee108c1df80390ad247bc2398fd901c200ac38e90490e7e054425a8015014a02a48cc8ce886b30b2403b4257a00a0e5a0ffc0c7018a34b499684230a4a07fc22340c7818a108c279825708921efc72f80c709e6108c22487c31d8a19b489f8c5c84af031427984231a5a49b43df8e5f018e108c279926d00ee06ec24b825718b907fe3e18ec5227e0e5a063c4b119ad03161ec8297018a031c1ac80770592234c3e18ec5227e07fa1acc0c507b20a5c063807706b207fc010d2b907fa00841c8807e86b303141ec8297018e0d6499c86aa83ff26fc62540c7818e179403b83d9007215a48f792a111a61efc60f942300ee083c1df90c70906313449784fd26a209e483b40c7a846234c3e18ec5227e19cc62d40c587b20a5c0ff80c500ee4c541fe84b90ae903160ff80c50aea0ff406389bf1999031e46987bf1cbe1f0476084f308460efc8068cd5222e3eb46638ccf0282097c4dc823b0b6e13244ea40c583fe01dc0dd84f3018e193c2c08b53199a00ac062458183fe010c4e083588aeb312c37c8c5283ff07fc03b931507fa1f2446987c10ed226b40058e7683ff01dc24b84f3077e108c25c81fe89af0504257c30b022507fe46987c10ed23b0462d8c53222e3eb46268c5502ce050470d823b095607fc110449787fa4e021acc02b06b1121e00c91ea872f3174a118cd687273274a118d5886b3135c66a430d8a7a107c0a184bf22ba13bc3508574851f1504499412984ce01846988b7920dd01de8028129095e01dc1ec839318a2508c665804904322d2c5a78b5104ce01841fe92b90996236c7b28d05121e179446991710f7e0b7c3d38487117507fe17d8112825301dc13383d9095e0e4c03083bf03fe508c5888b0f161641bc62e88d30f820a3c62d8525222e04a2147c8d30f821da4a11903f046613f43b68c4c83ff12bc0ff932d189507fe1fe807707b212bc1c9821902fe099c03f88db03fe132c14786ab0a4a4acc473891f0f821efc0d08ec10f4e243c45d83970ca2121c9e48b7105bd0a3e2118cd516762cfc66b8525061a1f2a0ffc3d9095e0e4c03b807f01d2086446d826700c2107c01b92b9099620e41e880530ab215847518ebf0b02242448e8923051e0b6c328848703be07fc3b1878306b208143298b75124e125c60044afa3da4cb403b83d9052e258c3e28845095e508c30e47c588461f144d690050a32002c01d8c65088e093c3e08c9d0ed21db463b822589fa08946e947c58f8a4ae2486c18f01aa46f2295c52b0bde05ca227c5fd089d238e06a8830908712fc3504831854604e400144cb8bfa099c0308219006e4fd42654377897e050c1bb84ee8f8b00ec4d6476d88460efc28c93db088d113e12a899b20dd01de22780770eda1f146878b5716a633ec68883bf0a4a445c3e5c8d302521f023e2cd110f8a1f2625c8c528f8b107c68889e90ab2507446947a3828e18a23b6c077089e26844b18df28beb0a8c4714565809e1db203bc9df00ee17d422785650be61f1462e866d0f3e335a03bc5f507b20e4c22780771a5a2dbc5b587c511a6316c3e087bf006e0ff47608e5f274240342ac8cd513d2) (ReplayFast.packedGroup 6 0x229e1518e028f7704fc91988fc82d305a4183849e8eeb0124693877f19a516662cc8d268eaf147456b45d587e232a22d1c559183916863aa87570e7e3b14867459781da22922c3d19525561f3a2bac769036208d42ba822284df00b409880db1b421f5c3e987611ef6301202fc5a304de017c1f785691dc6017417c859718b234a469385e7086212b428888e10b0e334c42c90f50335165e1f785691dc6017423982f90b2e23ec79087250b0e229c4c6458787de21dc20382910ad23b8c02e858723f9165e2a185a11e421c9439589090faa165a2d0cc8d19761536256854c80bf017c13785a30b422d946808d2b16ce31640fb85d51a4e107c2ab86a101c2058c2fac2310be917565b38b6507de12b428887751a5240f421e92370f4a15e40fe847f19a600ec80985d5086608cc3528eb48eeb179c9308cd3087e47f4621805b08fe15b43dd877516051eee21887b90f76142499392cc8b43017c13783ef0b46168479087251cbe245c20f8919137226b479087291d8a35ec5738e049373179c0cd88ef1afa06b41184919883e3c843948f7b0e5a1c9c01483ef25ea47f479e90a5128a155c9a885b11c9638146d886a101c2033c054942702c516c621f83ef188615b402d85b0922f3c8439283ef1232229c48b898c914f397c453819b1af12466790872d0e4e0fbc6218f3d0ada258c02d843f0b6342e496645a180be09bc1f785a3197e2cc459685a11976107c2ab89190bce26b465e45a1993245a439287b90e5a1c9c28885a1056231b22d0c3ef23fa310c79e847f0ada32f4966843104664c2c964405f84de168c02f8c5919e6112607180ed0456225a02fc3ef00be107c01780870e4a1cac72d8759089216c42d089ad8f4a265e02e8b888b4300bc043872d1dca03b42d08de30ab21474071812d23be229427088908b63179c488444981da3234974851d01be04b49a3934d1121017e1f7854311f616c481e843d00be48dc2bc8659089116c6790872512121cac3ea8e051bc6391c28e80e3026a4e0c49985b124f924262f388a7126614746f048fba83632ea453c5e710b243122d0ce6f132e378a137c8a704de168c2d088fb0b4609bc45385a10ad200e479087291d8a3dec484841f23de11cc8788e3f01c2433c0678139097e1a840b149098b4609bc45385a11e421c9448489858f4e4a9a2d0c039197e31645988cb3165a506c65d841f0a7a406439687251dca1e9c7e68c6d115602042d084b7197a31fc8d588bb8d064b5a43ec47b25420acc53141ad8a7a051c1d58697274a06b438482f701e1124629e841f006215642b085671f861a840b1823105660a8c318887d0dda299400584910e49229e2d188a7197e405c71f48a784de168c45388fb1e421ca476290f11bf622de0fb8f74914f31646598c9922d2506c39289b9083e229c23d88ab095612dc3508c7f02c608c4159814302722612455c42b1df5229e29e841f18b245748bd8c7f02c612dc7c791d48b331b946bc426f8b4626fc13780ed0b3222562a1851d01be22922ccc569007247bc950851d0b32038c45488a5114e137c2d888ac8b3332cc241859581be228a137c5a3137e09bc28b84c50a864dfa137c5a301da26e44df80df1152225c118826f2542228c2ca85b1115a139c34b8891025a34aa2cac9bf090622ea137c5a301da26fc06f8897046222a420f89c104de228445385b1115a0d241a58899016e22da137c9bf01da15642cc8595135a037c45088a9112e22ac44a8231092609bc34b88a3113a0d0c24449c1a14226fe646901711e926e671d9017197522ee68f8cb31bf622ec93e49ad9a56379465f89311c0d265e65e8d291c0a24c606d927c917f167c18245a387fa22fc98a85692066084c2d1856d132e347c693842b095a120c9c08cd3009240b4498499787fa22fc2b49033262a4e04a0d81bb1c7620746b3498d856235ea318c1390c61233e1728cd28b2f378c9768e4686f30ff42cb8215119e3a743f293c7080e0de2467c03721160f5420385851e29165e02a83fd0b2e163446789e892c7506c7234943a83635e2482c9050dc92506a128ad0856310cc372407b93220ac403d42bb885200f415d493b81da2692497c4290dc9064e1f88ca90325208601b805507e24134777882092573a74916492987de2fc2491c41f15b21a841d593a90aad2466350823115010d5e2b080f506ad245e2bc843d0e2a017c1488449a14a07f4224491587de17cc4924587a14a15a4771846509160b04166816b21a61bca16ec7c705ba1efa1b5c9e90b0e422a16ec72705b90ae620f83fd006e27a42b082c91319077e1f793648327150c28c8932808b179c11e8435093a064c7418ff5201a437493785c503be489c022836b0571244611588ee8e771fac744926a81ff1cec07f490f886a1b9247fc12d026234b2475c0cf1a5a04946744209847608247a348bb81b632ca33ccd9f0d6219e420c46cb84761b2a3c1d26b19fd1b8e2418aee8d971b2c93546df83ee4982264c1f709911b3e84488308d97200c2e346c98dc6124c28346c78d961b2436386df0d9e2bfa363c6c90d962b1c3638ac28dfb0504a00449f8282044a135c49f0f061bf41354783922609a447f472f8f063d0c74d4497a5ea4dc2189c3131175080e20a820280e3125c03844cb87fa132a1abc65911d50b1e163872e864b)) (q (ReplayFast.packedGroup 6 0x1e0e214863da38a12b431e87be8eeb021c022c7251cbe1cb43938ef718520112390c667010d1b2e35386ca8ccf1cb44ea87248b973a2c04445a9805e45a4042813b1c05149e3e087690f050a3e2e585ba83270ff407c86bb0326084c2b490550b5241e40ca88d483d3334c3ba8d1e832703e439085270bde0a3c0c9866703d23334214841f22ea156429885ef2435199e20f80371a160ff43334193851e107c07c85270e42064c0f48a191402354250cd1750ab217bc35f41938a4e1c840c980f90a4e231e2f78cb0851f149c39080f90bde03e435d88c7051d149e39080f91bde343429383f11432178c42b8e1e8a4f1c846868def00622fec0ce803701f23854293841f1436178c70f83fd00e227a41e8855908e618c40b181470c52143c24186dd255e047250dc3fd0e4234346f78a19a2d2149c41c85591dcd149e3908d0d1bde387407c8527142f1a1c8b4872b0faa04ec81346678cce0f4250ac53110721564212921c942700dc0028d2116be2d8c2b78a131dfa348a509c0050dd210a4668472187fa03e42f887208613051c01b841f07a211e441c85610c520f2c34c81a106120472508c5f11091283634385f100623c3a500c02f276927ce2568f5a93b700146b9452188e61482022cc2b008924262f98f0a808b01147204739828206a2248c4911c091cce3928e5f0e5a1c9c77b8e3d18423094022432982c604fc484808884eb08f42f387330e723b0477b91ab065209d2484c9091c7a20746bd49c59d862f02484c72d1dca2f022ccce1d1c7635e4217859891070014720466789064a845684571938a49e2290c5590c6113ce1f7891e8913109428c8fa3088d064e0028dec81f3017c244842501f215c467685210326314c0028d0b01c6111c3df8e5f200633342798fb48327001468589db032515c607c848900be15c4a2086668e8f3cf465346678a3210944848c888ae3017c24480f90ae207a421287468ae314642b885d507e250c22b8c0050a320a5c6af81ad82ba3e2207cc489084a03e402f81910ae2220c4f98519035a28042798d0f088a12b43e0866718a613cc5544667884a00343d941ad98a633340d6866693e715c407c805f032206b44f94a018a7a248a4f9c5710912017c2129179125632924f5d2251d9645a24efd1310f82305c42c80869107122402f887f0ae2122402f888292571464484c0291d9d15c602f819101f215c4244487f800a342a2b8c0610ae20eac34b887f0f4515c62b888aba09a01541f8803706d6101c49583e48ae3001470b84770305122607c805f032234342b88dc70912328c455812d1de2036c3928e5b1d0a417c6cc48ab8ae2017c0c880f90912328c6e38d0d1c3a12b409a914f0e4a1cac72f87592006358445589088913371c68689df0d2e107c2ea8e150a3a10ac241812d262e36640a284891179277e6868929a83638722b8c05f01f206444948d0d194600a42b88e1d0d2e14f48bd841f08e64e346cc80cf13bb03840548fee9253017c07c819117f601842b88e1d0f4714f43d14571895a343428891b6858b101c20786a081f3017c0c880f90ae20b144ee892919da314c29080051a16109422387bf1cbe400c66684f31eb124a64ef82f91251277e002842519420a5c01493fa93bb0dd400285d51a1600146e2943f1e5113ce79e84f2858b0b1407c857113be0014685853d13b9277e29e888313bb0be41f782310a3229f2441c0050c323282162c57101f20184002841f058a342c28c8417211645d423c847b0ab200146858b590a7a300468890df045a220a43ec41f0a7a050c96b81650d22122c1e586578cae0fa2162c42506ea1464162457181f20dd468685711b8e04cc43e8ca3243e1c943958e5f0eb2400c6b089dd1213242470a49dd994642dc686487d8baa0dd401b841f1c2a120c16483fd046237bc43e83d0876314f40a1816707624d422b8cd0d0ae214f41ba8ca31e421ca47bd8ec50e5a1c4c20f813901c23f64867800b08e645742548d98876306940d483b11d4115c6686837513ba14f420f8bfb00c207a484591751ac211cc23c8559005e421c3188d991bde15c496b49dd9a1a107c5fd80611c2a10ac16489e9092237ba07cc9eb01f2343c0028d0b07de12b421291a10f8221343d940f993d603e41ba89dd0c32329207cc9eb06ea00144ee8e1713be40cc0f485e51be203e46b149eb9a1a0dd470e84ad0a221eea4efc8571c45277625685130f75276e42b84f293b315b462149d59dee1c9c72f8044938f04b484949c181121cac3ac89bf8a3a4d1a4dccc6302ae318248ac00519a11ed621587b49223066c88f92788a13014c42342958a1211fc14a488b887a4cea07fc0ff2019186630c8f208c23184464f4859800e1d0a2b8c6910ad5017e02f85f3122a21642b889b912220b2414b85f31e761f040028521084a348425687b30a86222a4dcc91510b2017c2f9819292572fbc49549ad9a6214f4696491580be17cc42c80050ae2245414b8fb718ad21be0fe886e90b3017c42c80050ae2245469245718ae2017a42cc05f0be6001448a85710a322164690853d1265216625685f3238e1f042128858931b32b449b485990b21eca48cd0ff236515c62128570922f4a9c3d887231cf124269218ffa90fb0a8c43e48fda68e00bc9f2485190a23f6247dd02506a123862188e1b136d) (ReplayFast.packedGroup 6 0x45fc16091e708da08cc21f805b0102122c2358ac10c46189c3e385af0e4e106497b81b913b10f1e7fd8151241e0f1c62e882319050f1e9078ffb02a212b426287810bca149479c8c55102a31ea15ac061056a506c1e34421982e23121e3c25318b90ad68bc82b485d70bac4dc43c593d6319215acc4b0bca109c8e287bf1cbe091493d90c484eb037c44841e983d20ad413a83c5088d011e33e8046878b110c0308275056a0f1426285430a3203b407088a4878b21d416085bd22fe016c8f3848b0c4e188c7fd846b128a08cc21f8081084e16bc20c81b9188615b497b8727084106e615f83c7078a009489a81b8888f111c26285e919c112c6188867d0e5d111e9078427098a1e040a68841218a2f0a15ac27507de179421382b5055e49b43df856f19b2181c44490c4856b17940148087182e4b720fdc68703f509d6339844700e217942138275084e1794221926d0f823b043df8155218a0f041e18297074e0c5c5b08b5d0bca16d49e493a30c66349434286070e32221c3ce82b4813740fc9f3823305f6026c050801f2875111e0388005055e334213ac94b1a2901c6038886483d307a413a844722f22c0467b444783d2493c0f4827516020a5a13ac27522f2111c24ec64b1a45118e1df87b4888f483c43d8ce8888b109428992c884eb018422741e9a67207a2129c43d07de0a4412941e983d201848bc800519a22d04129c5fd07de094c43741e9a2f2335a07dc0fb0ffd064e256930281f70bfc07d4183909a1d0a038cc170f822b02023c67f083101160c98073008a0ff40238095083e0b2441c85670ac2163c0c1860d03d2064413a8193008a011c04a8073083e0ff441c85670ac2163c0c1860d03d206440388593028e2fec70a84830a3618a446a86dc83d301cc20f83fd1072158403885670b1e060c0a381e9084a001422289191c423342222c0050a1e14c4619862883d301c40f484451a3d07a603882c903d2233c680427193220c220f4c3fd005e20e42ac85e12215060e1d586970d4214f438186551f85042640d8724812b011c0c985e1021207a40c18095000a118c668418383d209c41fe905508e6011c0c181930212011c0f484250bc200142238519246235ca223c92f03d3064c0848047088e07a4686444783260424023941b0b3109c60238271088e21fc2238271008e12740c981090bc200142b24447808e064c2f0849d1ebe09c428c844684e3011c24e8193021209c46868d1f1a4e334c69480ff877e12b407f42718326042402382711c2a37bc70e8031255646ea084c3fd006e01cc027810884e3127402384b1128616a4392827112c512c66fd8d710e6645a224ec04703261784038849d0962147c04ac0951a15147e258849d032617e40238a128963011c24e8425032617e42f0851e893b064c2fc8071008e17842a781930bf201c40238929093a207425845659a4233443c18d228a3f147c28984468a9f34ac68f8d2719a61a1c1df842f13e512c69c38e3b141a38fa24ecd79142235f20c1c0050305124616984b0888f0014918854f1bf911164828d7085bb1e1c7ed428f883e210a022c03703260114027828f083e0ff42c489e8851f01140278037032601cc1fe810980f2164c4f483d5080e18442b24077800a3482022c047008a0dd401b8077083e0ff416489e907a215642398109000a342c50e8dec80ef01141ba80771c3a3434512819284eb001468588c71bd904266868a1d1bdd02563cf8ccc80ef064c2f080051c2e0dd40028f0b1a150116022804783263fc42c585931e2a101c8ba4045832617841fe804700ee011404a88390ab228840028cd102723ba204ac193008e01dc02285e1021228843748cd519ae14945e087ed088d01161fe8037000a011420f82c910720f442ac8473012a127413a8e2c812b00146918095274109d624e8a1d1bfd01162f08109000a0114716863d1c55011600280451a46348416e8ac0808b001448487751c820114000808904ea3a0a03bc3fd006e058c03b828f0c6235e2147c07702c6011c6bd8bc10fd627fc6b8407782c6064c02385e102120ff403b82c9107208c42b382b3143e00bc1478733010d0a3e1fe82c91072064c3068a1f00e60a3a194c2a30906298a147c559093a30fc2484077808e01dc71d83291a3d01de023816300ee34a44e28d2680ef058c1948c39186a391c806866704ea0222023c1930bc204241fe85f900ee011c2228839144215640c985f90bc20014668828f1aed111651085e10dd2335466c85250e1e1112374c005121235ca023c077032617e42f083fd000a1ba41648a15008e280468a4a15806e107c1e88473107215640028a27142a3492513c005144e0a3e344828e944f287470046e98326178408485f9000a289c02386e91c55289e0c985f9144e284e1fe8a12944f00144848a011c8518c620f82c91072334c1e88d550a4300bc290407782c60ff401b819300ee107c164883907a208c42ac856708e60acc3188a1fa65e3402318c1630bf2178401780870e5a3b942dd86890c62381a03bca27032617e46938077143d289e0c9859902c628962f08f0a944300146b44a13800a284c6924a1f82c61a7c118868d11e5287601786309437131c6f94a1984be08ac52c49d5854604e405c48d580fa1b3496a436d8d1a0db47d6451f800a390c6fe851f0a9d))) (q (q (ReplayFast.packedGroup 6 0x61a006c097001a02fc0028ca1023e16f43a3411f801a02fc0028ca103be025e00680bf023e32940028ca104fe003405f80051942047c652841f194e21dc00680bf18ce10a46298097192905ce00c81c2817f02fc0068173044a0a5401c8f3d0882107c0408061000a2fdc2b142958886089400680bf1e7a0a540028ded22d2305c3e084250a26112c4768564852b3cf443f4225801a08940028d0b0e1a3862112c17305f202fc006800503be08946854173823e003468780bf000a385c014917f0466021c39687290e263b1442840bf801a001405f8173052a09fc6af429584fe00147f38d0a84ff107c3d283ef132d089670c942b1bd905ce05f800d000a05cc6af8ccd05f23594a158d5082e7003405f8173000a0be41578e1882e705cc50d803d000a089441d8e18844b0fbc9b34173855e344205fc00d023e358c05f84431a1e00a49da8564817f047c0068d0f1ac6131c711400d823e00340b9829500c202fc13f8397044a0a5c15a8005192e50fc8b4427f844a0a5c0028c57253631aa112c44f000a315c635802f165217f484393b518fa32e429e83b30cbe0c3205fc00d02e64bcc15d80bf08da0a5c221804b1f56315a05fc11f001a05cc14a82bb017e317465b82251ba613f41d882fb0466331411085ef25b63cb2112cc8302bf0da446240bf852a0aec00285e5083e315c05f8c970ad2083c7c291c7044a10843e040bf817e32ac1d3814702be059c27e83b1013608cc4dd8cb882bf2c9c5918c7d019e2314411884f0e5a057c434886b10da1c4c13f903f05be219a05fc0bf027231f40b3851e857711b400282ba866306c440b80330e210aee62b84c718d50a560028cb4817f02fca1a41f982a621c20b9c06104a6018408f800d03f205cc15d829505f20cc41c28c9122c60e4a1c2c43f01024bd42ab918507de310c2bb856d23fa0be422184270bca055464385af24a6188c119921120450cc66388c630a660f1215dc295134231c402d843f241e02744138c82852b312c62e844306620f1a0b9c061001a047c0fc8173052a131c94d8c90852b05cc6278c5d05f220dc628417380c20a5420f83ef05f2131c59b8c9d0aae40640d8872d0e26088c17d90871906050c0b991450bde006400f80ad198a21f41e94173806205cc787850f11750a5662e82450bca10a417c8c511386205c34187690ff2171c3a086a518be14f41d986070e0907e61298cc118b6110c1ed8c6f02aa323c9078ffb104e3202006c619001a047c14a82bb249e01842278297000a2d8c0638cff005a038c0028b6116ba02342de8425212e45543e087c3008200fc3b48ec503f201ba15dc0051e7a348214ac12909122452094c06104a5040e97881a8817f39a4a25400d823e003414a80bf0052110c7af9132817f110c05f8297000a055469140bf8576107c05f8d23077e040c6828569041e3e141128ce9096e1ed2081c2bb005a348c0218423077e4a9c1c287a90bde04a41d8810319d102fe20f8445007215a41078f8508e612e405f444da54e120c3d040bf8bca02fa112c4bf02864d440b3816527d2121c9149281034502fe8e3802b01c21f0439f8769096a02fc1128ce2817f02a405d80bf02460a7468a822703a511162f283850bca2d745b08cff005a471c0d887c10f8e1efc3e18ec10ed21c9c76280e1274216dc10f93e70ab61574334823309fa338c25b90c7289624d41e08fb100da1fdc9d9920287d33c8406d86ce85770aec69084b91a590aee01480051fa6390214ac00d023e018414a83ef05760cc61f78c430aee10fc04092f50aae46148fe887505821f8c2d742958c32110c696815519ea483c67384b71ff605442f284270a32471c3e387bf0e4e1ee414a42bb81da038444f41f983f2246a006c00d05760014198870d1ae90cc628c8762857724540f7c005055e348a006c11f0c3200320f4c8bb1e1d003622181e9089a07bc66b8519001a0aec2a484f2857717941f786071249003666b85e5238e1efc3dc87c70e4e14642128147088a336435385c30ada0fbc198803b001a0fa4973847f128a331c840850c83df07a4226803d057607bc2f2937719ed0aee15d85e10bca17bc4d689231a6111362448cd7199e17942268cd9088a332407180ed0c0e22a2222c5190bca14f41f7860715ad07be01e925d055e33da0f4c425125633541578d2c837b196432b41b9819e06f208fc11f0372314c28989de823f06e40f4800522f2342a07dc11f096603ea0f4c1b903d23cf40f744038ad606da1f5c807004907be1f583ef23fa11fc621856d03de131422282330a0a100c2404445a046054428287bf0f721112240c7c10f8e305c39381bd25ee34420f7c3ef23fa10fc02d816720e612041ba814103dd141628991c483df434c2c441c3a1a610fc02d92f50102097415f81ef03850fae22184c50a0a150c07688a501c6241a0e1c3eb128a070a2c4c9450916130408841e9837207a22b2c1910a9f17e407c45319cbe1ee404985070466177a289c4430bc217bc07c41e9a2f24ce466641b983d206e428944018f763ca420091528a3f50cc734809a8a27506c15a446d800a32da15ac00518ad06e60f482b5249e06e21e3c155189d06e60f482b500c20f1c0dc844302aa111ea0d8c4e878f506c62e41b9a41e3fec0a891e708fe06e43558c828373483c7fd8875078e) (ReplayFast.packedGroup 6 0x415404a8f8d08e60a74181909e8257003402a8857001a04ac0de94230592276a0dec00d00aa215c006942300e204ac00d831703de06f414b813524e2001439687251ea6354c5c78b8b0e26396c01881b1043e088c1b18425095a0d9c3de86850786004434583c10f3642d43c7929083df0034a118071025600dc03181bd052e276c20f80051aa62e3c5c5853307fa27a4018916903620f442ac872d0e521cac23980df025a3b5c3898f7b0eb202ec0c7821f014e0b7a095c00d00aa215c09541ed9e4e0a5a00dc00d00aa215c00d4069801e207a00dc071001a508c02a81f9000a006c6b484cb052e104c200401b801a015403484cb003501a60388429000a07e4006844300d2015401b822f03f6178410a8c0b1bea07bc46e84cb07fa0864018872b052e104c4c98759026a07b49cf421580e210a402a800d06b2132c14b41fb898a08bc47786010d3e07ec47941f983f201c40de8297000a0034a118d73072238aa0fcc071037a0a5c002800d2846107c0958d691e521cb43b082c913d2193c6a9412b80e206f494d829680e3003402a806904a6508c48a8071001a0154265806904a601dc14b812b01be057425693030ea604c40c341c388ee12920dec00d09960152038c00d00d2015400ec3fd043217f49fa841f13d2159c01b83d10ac2132c95c8e7300fa0074028832b0c060af417b82f10b4e17440e1405580aa0cc4002800d056a01c420f89e90ab20dac221800d008a0a5c70c85f3032704b4774405580e20034164800d006e01c41aa82b504e200140349423083e018c1fe89e907a211cc23c833100aa35346ba8b9f072645a40968533082e0f2c01880df0e523c7c7bd81511c6e02ec69f80a51fa1015603882b506aa09c40068037083e00141fe83d108e60cc4034837900aa01ec10c821501aa27a423c81bd079607e401791690e524ed47bd83850bc20a946f58195025a064c2d380bb1b6e15f4052808307d50e168b4872d1dca00343b2807083f300bc2148dc1025a14cc0c9923b1b2a17bc0fc8e0a86f301c40068037083e0ff41e8847908e627a415a8297185e00bc1e5853301be064c78f8dad02a205141859312866301c4006841f056a0014198427186aa003403482b500e20014164841f006e0ff41b583d100fe30bc138436987fa0f44138807e86ab003403882c900e2003415a841f006e001419883fd06d627a41e88e2d0a4237fa198c36b1a450ad600282b483eb02a409181f4861b420c159847b1ff90aee0548330856b0aec15a8071001a107c4f48559088600340228a0b052d0aee15a8071001a107c16489e9001a1564a1182bb1306131c6a942bb801a4ae401d942319a220ec67f42b5801a175403842a5883e45d4845847907e201540de83cb0d2200dc164807b07520de438582a509c223ea157c75f102d07e634883a9028a18720c9ce37256a07e2049c14506160d52038c1df0126220c00281df001a01c4a1180931c2e3484221800d008a0a5c29985708127001404981df088600340389423008a0a5c70c8d230be63c9a049c00503be01c40068093284617942138443008a104c91840958ad23ef2049c07103be024c2138443001a508c02284131a1617b493c87c10f8e3b043b487270551024e0ef807103760034a118443001a01142098d0b0a4e49e2038c1df00e2220c0ef807113b6077c0388005098e3482038c1df03260a5c0068443012a00140388d751a4600140068093004237fa049c429000a003401891690a561c947228e5f2572242c7a44071800a077c049807119a1024e29281df03260a5c0068443012602520f7cd1522d237d2049d2250f7e397c2f28427001a4ae401d809304663d242b78005246234920c9c1ef03be00146ba8d23000a077c0068fe508e60ff482a8dff22d2064c39241ef83be17940f780051e4e33420f7c52d244a064c3df41ed87020e841d7890c83bf22ac006412b8a4a14cc67a400d8a3204ac80c800d0be63c92095c1df02560ad20efc519061a04ac0068e211895062e20f848b08d6232a095c00503da04ac0ef818b04fe1224668418b83da077c00286c5001a1094095836923661f0476085f300ba062c60641df801a00140f6812b1e7a1094221826703061f148d987c31d8a077c5af8b63018e22dc67f41df88860034133800503da04ac79e81830be6348438791c48307153c692412b83da0014095818303de33420c1c1df05f20fbc006812b03da17cc15781830a3224420c1c18319a90abe0ef82f907de00340f685f3030634b20efc3ef03be00342f981ed0256110c13382bb055e07dc2e0851923fe249448f935b19910abe1578cca857704ac0f6800d0be6335c1c28d0483bf00342f981ed02560aec0ef8d030dbe33520efc1ed001a17cc3c184ad238a216466587bf0f8607dc49a8ec6825707b4212800d000a17cc0ef8d23078e33fc01c8569025634848f78473238e0f1407087c103e613321e3c00d03ee0f161e2800c825704ac00643c58be64a948e342bb8576335a1cbc0f508fa16bc2338418870b00f421484c8855316d42db86331cee4c340d982a886d300341338443104a153c77941ed801a3c8460b87c103d90aa61548572861b016c3d281df801a099c0ef42bb9a0a1be4696429580764cfa112c1510225070e2fe901e823f50140918c4c817f12dc8c840979c52)) (q (ReplayFast.packedGroup 6 0xf1c68e82590a090abe23b83fd00fe03542b582af0e89183e3f483908ad7171c37f816286c70d8c2b5872106cd182e376872d0e521d847bd85e99062128c2f445f7a2821bb22f7c0770bdb00bc49c45e990ba129a2e8c683275d0dce10c83ff083a18241b9807d08be174429d82368bb310742f444a780622752224c97512d20c744b343e7a4e61b0a0a9c153091204040a98d0302a612240738cd50fc23cc462d8dd720050a8621b83e7255a005c906415382a60404150442da17a34921f9c53928210a860a980e7054205fc1f9842d0892312a216c17f089210d462985e7047a10b421b8fcb18be0e34328442d847a179c62b8995071a17643028c5e87e705fc1f98ccb1896038c28e842d02fe17b2216cc4b005a16f4668848300864a9c3d687b10c121f3439184a700da196c0f983f9108e03b4168848f13150fce20e842d086e18241f98f730bde05fc07680e30be70fcc44f45ef8b7a317c2f186a702fe03b406f88610cf226ba2f6c3ed213517a63058e34885b10b430485d901c600b475345d982fe03b462b848302ba147406f85d90bc6317c29c895b195a26622ecc99d195a25722e9c98b195a2562216d0e119fd0a860a980e70ba63cc42ec8ccd0bce332c5a08b3d02fe16f4668842d0b3a3af423c855901be0f2c950851d09064c5c66385e519b21a9c1508ccf028a0c2c98991d90b3e0c144d145e58c0a14e457445dfa1c2342a2ecc5d907fe08f42de8a188bb33cc42ce85bd23a24a8412f822b048a296a2eacad108a62b3a2e9c153083a039c0bf85bd07fe0dcc304821900fa08dc2e8c84705ee18ea0a9c0e70306054c28985d100560be41e390d50e62076a2e8c183096b144c16f84af807a126621a8e8082a70b240a942cb8e7e1da425a821e82a7039c0a98182855f1c4c40b415385be156c14b841f07fa00dc4f483d10ab2159c2b084791f8618b415790a902c605440a98505028a12ba105c7e70e69068614c851281cf01dc66a80e70342343c10585c118b5082e798848883434d3c24440e780ee33d466a80e718b6122469085c11a1e182407083f90d5a34bc2f184831282263a073c07719ea12248888d2f19aa178c0738d0f047a178c24487410ff23b0418f40e78912444469783ff1a4201fc304821901ce03a422f848f0342120c353828905962bba03bc07704150ede0fb830886e7182496c420b999214341fc820b086e3dcc67c85e31e62313c07685c101c2263c3048cec841733c42868101208a33aa0b0c3f90432182495c807d00a6014450440cb8196314a047c51b151901de03b808e8197405c685407780ee1744080919f06e6032c6668cd10bb2332a065c37301c200ac29d841d07f2467c3b3862108be18141db81472782200437892a1019617540b28acb02a2082a065c49901ee058450280cb0c490ede11885d3076e17540a1816525ae1bc4247878a86e7312c629853b07f2467c22f8c570c0a3f3462f87af0d4e1c9c7fa42618a764f0413083730351175666f829919b9174e1ba829919f9174629d863e800b001445345c7800a234a2d4c0051f1d169e00287908b3300143264451800a11422b9c005277515c600293be8adf0014974456b800a2caa2b2c0051659158e0028b308abb001461d4163800a058a2adc00516c914ce0028d288a5b0014611452b800a378a293c005172d14960028be28a4300145e3451f800a2f9a28cc0051795144e0028c588a1b00146794505800a3392279c0051a5513360028bcc899300145cc44c7800a17da25cc0051c3d12ce0028e1c894b00145fd4489800a349a240c005186d11b60028e4888d7001465e444b800a391a222c0051b8d110e0028de4885300146f04427800a34ea212c0051b61108e0028d90884300146d74417800a31fa209c0051b5110060028d9887e3001471e43eb800a32ca1edc0051bf50f1e0028d1e878b001471d43c3800a38521e0c005184d0e4e0028e3e8723001465d4385800a32fa1bcc00519190d9e0028ca286c700145974359800a37ba1aac0051c0d0cc60028c98861300146de4303800a380a16fc0051a010b3e0028e04856b00145f442a5800a343214bc00516cd09c60028d7a842b00146a441fb800a35520fcc0051af107be0028b9483db00145c941df800a35c20dec00518d9060e0028cd2825700146be40bd800a3582047c00519a601dc02a8c5880ef01dc1ff91110a764b0404785bd19a2174c66c408f87fe14ec22f8609258244442de808f1a4a342c353851b047a2a849478ada811f0ffc29d845f0c1201cc960859d1d7a00dc08092a10b26163c03c807d00a626442de808f06120b3c5ac8263047a120c54f408f84621e2a03bc00519a600140228b6516ce107c01b802107fa27a4680807f07a215644c88309055e058a02ac03d086a0152038c51b123d015638d8fd88037332c05e8c50801b14f40d4400583be110c006801b008a0a5c03b80050a6617cc92640058036144c002801b00ee110c006804503d9001602a8071003600146af8bf708860034022808f0c3e385a03bc443001a006c0228297000a0154095807703061094307412b80aa01c4221800d003601140028cd116c6023c30f407182564a6c038412b83be01c429980050036388468540718886003400d8045052e208402a401b80e2003400d81bd041a089c09583fd0ad2) (ReplayFast.packedGroup 6 0x17748c0423d81be006c2ce88a108ee08f469641c982fa00040ad81290a3a020c1ab8267011a03b407e88bf08363af42ce83fb0c8a185423e84c108d2045c19f9025072e07242a2891e83930724229891e8393194c135417d803600040ad88ff01be426404692c502b60d5c0be8ebd0b3a1914308861508fa11a43e4417da58a020c2cf88bf1d7a16741fd80370c8a184423e8469152205f4183817b237a3f7437a81c9100d08e60ae889282b7006c000815b01be08e41c084c282b708e41ab841d000204a4133801b097e05141f983bb05e6501c06f83bb028a12fc2628317011a4d0c1b8811306660cdc4b9895712ea25dc317815b106508e625a800101be04a4046817502ba099c046889301fa08e446444c3898605740c287550ea6305c80c885319d1130e096811b19d112d61ab80010252006c04680df096a0e341f98d31025a130a1f9c41d07e5130e0a282671122503c07e80ef116a0bd443944b5800204a406f8267011a227407e853686af006c00083570a6512be1338f608933099c1c3868d026e272c4e886f7139d025629a8094880b020c71340958be2025202fc03d005607dc20280668003017c00080ed01be495c2a182928003017c9ac800106ae122202fd25700bd12368c485c904b1017e24680ed0252037c02f85f90a920a4e28e88a480bf017c2f888a884c71074131859d01064304149448d8252099c1fe82c926cd10d6034821e84170e3434387d0825304a41ab84350416314a21ac12906ae006c68888570bbd0fde06f80a920d504a609483570036057404680df07ee16fc62e43f78a6616741fd8f312542348c24185d3117e280a094c129253a215c1ab90e1078d04a61ab90e10252315c105c20b20050e56076915a86e7107473e837285274a742ce841b087217ec13188f90519098e1ff8f7e848b1d6c2dc423d803604b46e88cc08213155418585ae80ab131409a86fa800311dc09880df20a2000406f8ac480370154080801b0b7a0234122829281fb08dc13182cd1d65015600d8055072a042411e808d01fa16f41fe89e105250e5600d85ed05490a4e12f8292821304242894357825a3bc40ae85810e55076606f8094836f41c440440fb87da106c906835707a5006e2f6805500350256454889f08aa229200dc01b0202006c1ca8513041a00d426280fd011a16f428682970a5211dc06f813107fa15a482a89e903b203d41228407081203ec11381b7012a119414e87e500060f1c86c873c81f7131407a850d0262058c0a78e990d1a03ec4eb89530a0a3aec11b861a80370e5400d83f701fa313c09880df08ee31440198435225e40ec00890c287ef03f42de816188360dac0b0401b872a023400d82df0066091481f876b1ef6207c0048498872b02340a9438fa0a640ea1b1cf5505110b6e29d841d08ad0b2e2f085f100bd0b1e09e82ae81fb05fc04680fc8553179c15442bb886614c215ac5e711c10abe0159124838714a40e142a19336123214cc9e50c3d09661f682a081271a4c049405f84ce017a124c4c10df9091e15f82c6843311ec30141d988d219220eac6710d35066e0ea906103b10426017836281fb17b400d8101003603f415280450b82144a07ec0210a2603840a98477041e15a401c8513007a091421a82cb205d02168ca87cf0fa6021486240a78986135a042cf7b002202ea00dc5ef010a006c084819b283603f479880a681fb00c407e8ddb043243c464742198b7a05820cdd41b1b7d042600d808502a633ac08484af189d042625684351e6233c41df87bd0ede205a07ecbcf17a61c846e440a78fd2323a00dc109010a006c48780850bde042400d80a7283603f2053cf311d7a1674888855908e6064405385e30d7d029e6f88ded0a22029a07fc50721d61f7207ec7e91949006e0a9801b0336086411e80ff086e068414c8c5f0bce03f207fc0ff0532315a10cc1530a2212b40cd8c5307f210d43258d0b086e06840c88d090bc61a9c150856d0b861fe43fe8f410fbe1f6c364857e834314fc7c5419b9e623af42ce91110ab211cc288819b071e10d42568f6b077e34920cdcd0b1a120efc26e401b82a633ec0d08c5103361cd43d592a719fe0fb467d801b0ada0a820d0c511095a10d4798859d19fe11cc1df91112586341a084c1a1010a17bc08442058e0e0e543844109a836106c084860907f2369c3568205124a405c2f18e42840b4fc466141a18bde02140a98109083618241fc8da708be1ab423b850f034208143258d24840b178c3438acd23b62b7a0d0cc5718be11dc053c3bf014d04262de807f9e620fec2ce80370d5a01fc73886090432065428440a78d0e1372042c5ef010a0c2421492470a1902162f781a1010a011405388650e4a397c923835903360cc2053c30309660a641c8408584ce01840d0802f0bde021492385ef034200bc1338061010a183c10c855d07fa4ae401b8ff10d9a00ec10283c5077e029c68e82bb0841029e10c816310f20fdc236408584ce10d4181851f0a4a04ec23b8109066200f40708085119a1c943948e5f1d8a3dec7fc80670176091c12482db014e39b2084c219056a0ff401b8ff1023a1b341ed82591a3a108c08488c484b308640b1887924560d542f0822f224106862f782df04b201140d082a484b3054c25a82df055e08642ad829707fa00dc7f886cd023a)))) (q (q (q (ReplayFast.packedGroup 6 0x8248c38383073101ce2598429091240643948f7b089604b40178421029602a405c829d00e507062598429091240643958759137e058a034c00500d2111415284770a990236098838e80d301a4a0d853280d30014131808d006e11dc09880df00d2070416f91950fae1f4c12b820a838308ec2f3803324d606343b58e890eee3dec3f58273000607042da4069811a00bc80c872d0e521c4c7bd80691ced098e04680ed112907fe00890c4800b00142448045072212cc2258f210e5a1c9c87885b107890016002941b04c607fc1524263808a144a0ffc53304a607fc32583c683ff059c2f3917f03fe0fbc43b8c43081215f4994849e84a7169c1a78504841708ec2f38ee51dee1c4c73782731cee15641fa41ff87460b7a042c0e108ee04ec04240738bce08ec104808907021cb43928ee525164d7c8d54005800a01cc24484b3089601141c88f210e5a1c943948ee50e263dec7378559130a0f142e383ef1dc611cc7ab82ae820f049c0858107063a05444fa85ca80e7506c299941b008a0a94289816317821fbc7bd87eb1d1201ca002c005091214cc152804502c60b7c2898bc101c211dc3f78f7b0ad500160b180450b8e506c01784b307220c0c002808b03ee038439687290ec23b147bd806500cd063639f876912a101ce23b8e77001e0b1a038c8c1069624f202fc6870dc101760968ee90b721b543ad40498a5e082a01ec1ff12390006038805f009201cc0008f210e4a1e9c21992a704d5006e743857e800300f4080805d0036000401480e1031a3c843948ec500ce07dca0d8e08831b506c7114001800210dc1fc82db0bc2106c15880010a76017400d8d171e42367439692d71dca3be2039c3f90836000430492a31b4e017400d941b00e5012602f804900ba006c219818d0dca329a0c6c05f00e20404024801b00ba32741fc841b000218249518da71982063465b411da02e3862039d0171c81017e02e80490036317403880731a22038402e801b0202017c682407380e2000402e80490036317420d83f90c124a8c6d3849d1a5901c600d805d0a6601247f3846a809301242ce8ebd00e2098c02e8f312542006c08e8101210608c4039843328360a2c135411d8092167475e864500e211f4233862b01ea1844131800107f60174798803700360a44888811d0d361ac415e839d02d2198c150822b0b36094a150c05d0036348c696903919d10a4608080488517017400d881d1c4509ae02e801b0dca3862131c0490002017403f4253a8363932038c00100920fec29d845f1e6216749508ebd04a601c408082310b1e23c2039cd231a0a0ca468d4071800201241fd853b08be01cc79f805d0036051c162862900e23122129c3730093006c02e85330092506c225404980ba006c20f836b07e20b24024816305163da2024c01b00ba0b3c000814700ba006c20f836b07e201241df825307be1092129c3bf0aea4d5a11ec6870be23c1211cc5e10be203e2112c6bb0a9d07f6344868d08d9072620d91b482eb185c9e2406b8996011202ec05d02ea01ac21981c90dca00040fe84390bf60fe416d8f210e4a1e9c953941b1c2d07f687883c2839310cc0ba806b0dca000492b804506cd01760ba806b00ba30342ac8715214a10f41f7829103fa41543d2803b08fe15e413f817d000206b421981c906ca08cc15085e1221907261c88331095a14448b482bb0e4906b6798804482eb495c0ba417d8af20962086c903021905d60358001054a0114289803d02ea1dfc244417580d60004022817480d705f4a0d806a831b00c41df84ad08661e1c8dd417da4ae01ac000826700c2094c26580cd878e192c289406ba4ae01ac000826700c2033412984cb078a43c41c840cd80d63f9c000806b099609fc06683ea80d7495c244806b02eb144c13f815ba02e0f1a094d1470445043620f808322ba02442d5821880d7132c000c0010036043467b800100360434035941b1bcd043692b800100d610a4046d41b0a1901ae0468001003633dc0868c91005200f4295841d17aa2f5c08080e11b821df468b85f71bba01ac6ea8557080a051412c80870aee1c942d78e5f0cfa0894409410d80360004046852b021a372c79889bd1bb9043600d8001011a0dcc295408d821a023409480011632107c0008b1b06f210e42fd83f9020209fc7bf91b9190e322c8b4842f0092120c843872500d6397c3d38083097e399c87283e1051a08cc0a8856d07a2175c00c93ca82533f9c086c08d0002313c13f802b19e203843be408d800202341648857021a01ac094929d210e33ac67882e519d904a6035850d061223d406780a9077e0124832410d806e107c1fe83d108f211cc4f485670ac21564164808304c62f2428684cd061218b410c8a1d02c6051420840cd90223f32048c083097e1062000c10d02520004066809102b6057609989c082b7006c4f18cae821b04a404880cd0002006c62e8d1b070e038c28e815d2006428c0c640918a3a06b40668357000204a400d8d1b025e02447988d22819b056c066808d0002006c475814b02ea057445840cd81be05f40868343112e05f408683350002056c0418357011a03b472788bf0156033408b841b1d7a167401b840f0c8a154c1cb410d825200041ab815b039205f406f801b062e22741c68383047a03d411c80f7021a459444d88af0cd6) (ReplayFast.packedGroup 6 0x14611689fc80971a5c6fc8176806b00d4067850c806b046c06785048007000c000804a800700040018045042a060c01a81630266270405e40358002000c0228183042a00d44258426806b00040018045030600040a28215017a037c0968891281e08dc0779407057a0bd445c88b304d2096c45a40258e6e3a12010c6a70862148c155401d826650ca001c00100061cb403580890305000e000802103f601ac1068183003a3bc402887290ab23dec01a800323ea0a741a64003800200d401081fb00a2156400e81831de21cac3ea87590e523dec017871300d608340bf8025004606bc11182fb01ba38dc0018427053a074c113816306420c6402981f9097e4b1a029c4c509aa053c87c4035800201442ac84731ffa11dc0fc4025800200840fd80510ab200740c18ef10e523dec3928e5b005e1e5c389806b006a083494981d7044e0a740b18053004a020c21380a905fe04140c080b880a7000400e81831de21ca47bd80510ab200bc01081fb00d6083406f8df680a30004772806b030600747788ee90b721cac3ac805102561b5c36a80dd031d0146000818300d63ba477285b9013603040b181f9003a3bc439587590e2605fc0288023035e12a4111842705f60c748a289b502a203740c240518002060c01081fb00d63ba477285b9013603040fc8683006a083402881d70192037402940c9800200840fd8035041a00740bf84c903de0e841d78fdd00f230441e4940706560c14064840d101626d2029c00102c600740c18ef10e561d643948f7b0d061784017871300d6014c06b8223001e02e41938981031e403c33640d7863a0c844be4053800200740c18ef10e523dec2f08713004207ec035820d02fe014c06b800f06c5035e00082f702c600740c18ef10e561d643948f7b0d0600bc01081fb00d600d40bf80b901760c9c239818f0a1e13b40a480830655014e00081630d06060c0178701201e1e3445f89b5014a251405c80bb06420c9c5568493155d0146000802103f6060c0358ee90bc23b942dc86830136030406b801d1de21ca47bd802f0e2600d410684c903de0a740e7885501ba02e46fb800f004a087c029805104664fb206ec0df0039035e0b18035041a007494981d10c8e05e476d8eaf0e02403c06f8448818300040fc86bb003a060c77887291ef61a0c2f0802f0e2600840fd806b006a083429381ed062e089c4fd83a90466087c110800f035e06cc17d866903a20d4c14e81450172030421380d701ba18d418087850e99026e0008ee5030616e40358ee90d1a058c00085e1004207ec10689fb046600740c18ef10e523dec0178713086901ae0008183025a0072010c00107fa060c018801d006e00840fc8839083e15641e880df025a3bc4239872d0e5228743898f7b02c638dc05d8427014a003c0a281288043000426280690002215c0ef81830062007409a808b25561c9200ec0010042000410a809b003a00040358068803b000409581ef030607d40b18879003a09c20fac001037613240f78037083e0da204dc001042a1324145809b051606ec0b1830d00020a2c20f81830a7a3da43948f7b03ea109c0a1915d282a11cc47141f59ed21ca47bd82a3006607d41fe8aaa85170004265806884d701d4225425f8722506c28941618bce03fe03a8e3301fe178422f85390bc6064207fc00101fe064429c91110c0a1d5c6a240ff9e62000428d86a70862357c241825f02c234d425b80fe84bf00046af84830d4e1aec2de91d9195a2b520b0c001199a12fc28d86a70d7616f40b083750272097c35b9025059a0af408b937d01de410212fc25f0a76050c4fb425f8002357c2418d450772037c5038989284a2ae20b0c001097e357c24186a70d7616f40a2930f0d4619ec06893fd13e214ec0968d4480eb000403a825f02c2358c71984b282c3097c2de8001284607e403fc07f02c1097e0008075194a31bc8e58390847f1f743fc94371b9e094a0f2c45515a901d600085bd04d601a412f804f051600d413385bd0876407446c90d304ba0204027843b11b2407416982bf03d6079403a80ef047e106c24886230c4e11bc9ee425f800207e413385bd04be08ec18d428b8522013c145843b07fe00dc75e841b257e01e2148c00103f2355c66a91690e5a3b9418f428b800216f4034426b98b609ac64d82ef22d109ae080839084c7040464d42578f9e1fac2d984a30afd05563538154836f020c0db42538bc61d020aad345127e0e0475b86130da1026e13380610f45008601081fa810b43ac3fc4069800a012e0fc941b03050016002806928460e442ae844b04ce01842448029010a0f14025815502ce4a9c23187a90f6212ac60b87690e463da4045809b1cf2058c08c830303e6029c4738227007202b42014155878a508c1c88421019b12dc2314085889602149078155085102162448829084101a60028069012e021403980cd0052453c3948ec503b6082e0aa83f0812f14340aa8532810b10fc02d8005010a14a409a81c101be025a042c08500090706a11815508d5025e8a7872b0eb2025a042c069284614ac1bc802901090336a11846b00960faa039c52b009623d2034d42300d2483ca0d80cc80d3508ca0d82530a2500160028069085212cc2258489025a037c01785e720323c3c774872d0e5618cc3898759242a070418b807301ee)) (q (ReplayFast.packedGroup 6 0x1d847bd83f901be17a2164c10101dd0aee338864085730cdc1b383bf07ba32820f6c1c324ae003a077c00301dd011602280ef21e20384082841f10ee0fbc30581ec85671a1c7ad42b185622af4173898685630b8417189a68333066424441c58c721a6a0cfc0cf0b4d066687883c4822306bc3538352806707dc06d802b025a50cc39687290ec23b147bd80670066002c23981c50ab2457a074c6090321039e2c1828080fb10dc073942507f601f2073c437087607bc1df840f080e05fc088850f0a220a4407383fb00fa1b34074884f06ae050c96b915d022a39d43218edd11e1044621d81ef07fe0efc241892d087601f4366840f0a76067c0cc8291022211dc01a8357289244f2156c385001e011422142ab855a31e462680cf05550ab618f91cb001d0aaea0d8c8101be14740bf80ed001e229429c8c85242a406c3aa42a1877e10ac897411b819e046c626402582ae009208fc11f280a3152083c0df071a041a14cc43b0ecd092660b8ec1011646ac08c91428453146c49041df890602220e1c1c3088e323a0e1cc4f06f21074177843b1ef200bc0ef8c9106f214e46498fe10385077e92b837883870de4177843b0ff208fc12993251915022683d8506808b022402241c1854a00d47198c5301c203b40c48197854a00d421d83dd131a47444b6418d887620bc050934b03510626080822a82a731e425b802f019e0b7209bc7f51ea62312094c53b083a4b5c8ae8143227604a41ec813705160ca41cf83451e3a0a3c34984790d6647ec0ca82710a36120c3758ab6826f14ec20e92d722ba190c89d808308723b6494180910abe3b7419a82491ea104a689d841d01ea10e49418091091a07e207ad19f0655037603180ec818b0edc2224015857e005205dc37d0d69026e03a8cc08127020401a4089a846000a019c03303ee036c8748f9080ff4b8c46d4049883a398a01ac0dd020203740248089056200d403f82a0806b022415880dd07f2106c7758559006a012415d8153095a0c6421583bf1ed5022602482bb02a612b406e83f9006a0c6424181df00864bac08787ad0f620aac3e687230112070c1b1408981ba1ab483182a080a7020c03d4049a4ae037201ac035009209fc15d4049806a13140a9403581ba106c0ef83331c5e0a8406e925723120aec30282ab0e7640d2007c0c5009200d4096805308e600bc044872d0e521cac3898f7b0eb2037c05d800f217e000c7aa89ee80f7086420f85ab012100d60628001012600d402480df025a00bc029847301161cb439487131ef602ec052800f025100d6062800328460124029847302fe00d403d80c502fe012401a80f48127012406281190136058c0008145012603d606f802f00a611cc045872d0e521c4c7bd8e3701763d5c21240938006508c029847300f7100406f802f1fda38da024c0c507fa0314024800100f60b2416f407b818a000c027803700a606ec03d8049000220e423c855b052e508c04d816302fe0f2c07a80350456024a07ac55b009200040628839052e014c23c83cb0006013c01b81bb00f60124000809b02c61a4c062800301be14cc02982b90a3a10c41e392a109064c5c282814506164c4c4a6819706a10126062805308e6000ca118297054a037c14c84890262012411284f2818b05fc06280ed01be026c0b1825f0a26224404481450e4a396c2b740c5825a144a04dc0f501de020404d83310ac6159412f80c501ea03bc0e080f501360cc412f841f225a03d41b3846b070e11cc06f812f026e1ddc7ae413784761da45ec818c81eb026c09b80f482bb4bd41e04137862e000ca11804f031103d6001942306b2057416f409b862e05fc0dd809b04be000400180532846013c22080f510323a6411488d9062204dc0a786648137026c001942306e1026e1b881b10136105c2d483f6813712fc07781bb062e05fc06f80ed025e0a8c0198513038208bc045844112ca1cb415682b310321c4c04d861724224bea1b8c1bb062e037c2fa4137826604dc24441079d0a055c2918f6c80d3396c25b90c70022041a000c00100d10dae000924086d300042b9436580021dca1b1c00119910d5e0008d4086a70004638434f8002149a1a6c0010991092e000824a867f00046b143378002319a19ac001170d0cce0008cd4865700046ba4329800235b2190c0011a7d0c7e0008c60863b000469c431b8002109a18cc00119a10c360008c6a860f00046b94305800231ba181c00118d10c060008b1485eb000463242ef8002318a172c0011a9d0b1e0008d448577000466b42b18002312a155c00119b10a860008ccc852300046c0428b80023592138c0011b05096e0008d4c846f00046bf4221800209c210ac0011ad108360008d4a83f7000410a41f98002357a0fac0011a8d07be0008d7683db00040fd41df8002332a0ebc0011ab1074e0008d42839f00046ad41bd8002354a0d9c0011aad06be0008c72830b00040fc418380022c4a0c0c001173d05e60008b8082ef00040f7412b800207b2082c00103bd03be00081bc81bb00040c140d7800204aa064c001173903060008b7e817b000405e406b886217ac36540538002014c00189e5006e013c034844107fa0f441ea840b170601ac03c409b813625b454784a1150d026e04d896b09362a2a04dc495092625ca035c593237d014e01b841f1c1d) (ReplayFast.packedGroup 6 0x315400e822d18a6006c21d80f7096e02a417f812302161d3c389936118ba17fc18989c9029a3ac40a44021989a0074629801b000e31742f3843101261d3c3a58ee50e4e1f7404d915f07da0d6c2ac91fd053215b42c285bb08fe070c2e285c30d064e1401082330d4a143c62f90230e06034c4f6409b98ae026c41581c2813744a400d4093989a006c742811480d3006c20e8007003a12ac25b8c8318f20aac8d581c30d0614ec274401b8a26006c235825f01de107c00781c3000e01a41eb801904fe4d441f5815f082d01a60778081000e097c00e841f003611ac220800f038601a429e82ad0a260d9c11c87f302c6051c18a85650ac615641e58ee9019e02b49a84069800e097c20f800f0386457420b851300d2057c1f5406984be006c13f846a8037097c00e80ef083e144c1b3800f038608e4003801b22ba105c4278121118a0efc39283eb1e121a0c9b5806902c5006e00d8417003a16f412f800f038614f4306851306ce08e4077884f02420efc436922f07d5006e12f800f038614f415686a7003a16f430680ef083e144c1b38239000e12fc6e98143204a13c443c8a97067a058a003c01d0036040c003809301360f641df814101de003c235823903864a84241841f005e213c20b8dd3204a07a429e860d282e0ab20a0c3f9000e1074081801b028217842f385f106a6331429c86808283026c1ec80072542006c0a083530532120c0e180ed0b2905060498007083a026c1df8141038614ec14c802f109e07a418f41418126168c049809b07b2001c950841d003a485c1e98019004e021c3929285210a0aac0a08231090623a20a0c09301360f6400392a1003600740a283f30d4608ac8ec812d13a613fc4e6409b8206006c0a083eb196e179c04d81c301da14740ec409b82820fac04d830c8283024c0038103003600740a080ef001e15942358239010210fc02d81c3083e05f407c86bb0d4e146c3f9867915ee058c44684d91d2a213c20b935102d205ca0bec093000e0074077802f083e006c2358431001e070c08182390aca158c30683ef0aae14f462182490ada26da0a0c14103860fb40498103000e0a6400d8353086e0b6c2f0853b083a00bc80c8f0f0e5a1c94341871325ae0c7c6e690c6828305041f6843700360d4c8fe84650126040c003848b0a3a04b401288fd055632bc0a29166828309642b684310206024c2f3832e8127024c0e18513006a026e8948006812714740bf801b18ba10c40038513006a2c3400e847901be03b40498c5707da47f423f848b262e0b041688c4d21a6125a049c0070a26107401a843b0036317404983d909064a844cc853918be19e435389a2800f05f400d8c5d08e6026c0a081c30a2e12b409884d10f9e1f4c0ff8f7b103e001c8624141803605f462e8431013612b408185e704be00d421d8473003a14441b68c55030631340a081b0830714442568035024a134415087cf0306315a0d8c6e702ce007c02c926882fb006ca0d809a8207006c239801d194e10c4081809b003a365c0be41838f720fb492d417d803a314c8978007071d040e00e833706ce040c08ad1290385040e00e8367083a0cdc040843b0036329c629817f01be04b407681030a72138433c89550321040e0bf80ed003a314c09680df0a3a0d9c20e801b194e253c42f84e722c20aac9c688de80930b0c169821d27e9006e0f68115020611cc07784390bf606841fc8101009206bc17a8305003645a208ac10324ae15942b1825f0882020400e80c700f60a3423d84790536107c20b8f511046033c20c81510aae4a8411589b0822317c498441038206316c2898035087611cc0888c5f02fa068462b81c302620a82088c10318b600746298473047a15fa081c513006a10ec5868b1101260a340e440898a26106c01a85ff08b9007600e80892396097a044c01d0112040c0888255251e09e408a86090d820ab208ac01d0222022412a860908d504460448111038618240074111803a13f48bf81110c120222088c01d0a26105c1f584b7022211ac8049028822310ac1df84b702060ab4353908521d61fac3ee93d502c6051c1d3943702a206a428781de8207181c044c01d0222003c2b281c301120ec429e83b3082e113c2358431020608cc1268251040a198400781c30762105c2b2856310ea41741f582c5077e02fc0b141038a2645fc1f583bf109d0226088800f038600742b2844f02220ab400781c3083e0074040846b08621a9c2f1808907d610fc8bf920f0cf208cc20b888d26a6094a044c111055a11ac218801d001e070c2b28563077e02243fd8417096e431c3c487eb0e4e4f5412981630466051c1d393a502060a22044c3bf02220ab423585e30d4e10c400781c3003a143c2418089095612dc20b814302ce13f40b28589251e2bba088d1cb0039020ea0d8304803b00d40c1830101de182400e8207027e0c1420e92a30386040417a8031025a022c39687250e26396c74282ab010612fc1f9814501da06c406f822310b60bec0888115087201ec00c83d08223070c0d7852306a6044421885e3059212fc0a289f9204a476498742c983860aac17584b70a15081e1fc80ee827f506c01a401d806a0c0c16482f50062007418284ad027e1444103401d81de182400e81c305c30fe4951401d81de107416482f5006a0c0c00e872d0e52))) (q (q (ReplayFast.packedGroup 6 0xbc110803500a2058c034801110f2035a008c13f030a107c001853d22ba0c6c077802f044200d4014812701161c9472d84b708624b940088f6e80d300bc110803502c604fc0c2841f000603bc014847310f204e47b480e101ae1ca429e8f7b055e2bf405283770635014609f8185083e000c0778177069a014414786a1063603342ab810480a304fc0c2841f005e088401a80ef0052035c2f1805100d205646fc406981de000c09f818501c200bc25f81690d6e051c0b2822101ae1a9c1d3831704ce107c0bf812b069e416c0348e75032a0b5c75d897b1312268c1208243090a0ef2034c13f030a12fc001814702ca416c01781690d6e035c110806909be4ffc9e783ef020901a600183a70185014601a80ef00520c6c028847306d22772028c02f044200d4077831b019a041406b85e306d200d409f81851dd20fbca27400381de00d409f8185000607ec034816300a20c6c0a289c680a303dc0284069805e088401a8069063607ec09980ef005201d61968fda80d307ec0178221006a04cc00180ef005210c409f8185097e022c39280db00d203b403a4083a04a13e203ac83d0f0e01d498d8893204a140c457407582a2034c75584f5114501a60fd80ef005e08842188035005204cc06d808b0e4a01d441e878700d205440bd8eab06fe13dc4574075800603b2034c1fb005e00d409980ef0052022c034800301b61cac3ac831701da41a42808503114622bc4a29025136901a60fd80ef0006424a028c1fb01de00d40148ad3063500be09f818501de09fc80b8104804301d411b401d8c0a03a200dc035000e006c145802104b6038c00e8237005208840968ef10e4a1ca43958e5b1d8a1d640ed832b086e0fb42ec82710a6a063c0c3838b02a20ca4110825b083a09647428321097e1014084930e8043001c110801b003a08dc14580f5254e1ec439187a9182e14ec0648e791ed207cc19483a71e3a051c48081a9274a03c415e8ed50252099200ec01b0516001c00e864b065500769a782208037007412d801b0652001c1108f210e4a1e9c953832b0e523b14010853b283608da010c2210202075c0fb83ed083610dc0c080c908ae45b4a0d80e1046e20d40a3855708f200ec27790150d31007600380290442038c85e832b1e421cac3ac801d04e218148c4401d825a485200dc0070442106c80b80e106560fb4080860b03ad001e0108007005e0c12003c02100a20c0c01a801d066e006c7b4872d1dca01a40d785390042007419b801b000e0fe40e484db21960d4a034c5f10fe501460108035003a0cdc00d800700a2070c03481af0be2020c182841d0a7645749b58683026e16da041c021003a0cdc03481af0be2212401a406980a2070c0108035000e45ec0414051804200d400d802f060a01441f9884b063d014600d8021003a00d419b81af0be20e34104925706a500be09f8021804246a4010805100d200bc00d8263003a329400d841b000e4a5c2ac83f9079d01a6a0d802080bb37e40a2869912c202b465686a280a3017400d801d0112024c0e1809b00a2054401080cf005e022c39687251dca396c034883f190610c411d86ee80a33ac429d843b014223440c689370b9a051c028409b8042007465382b9109e31e2049c02110960aaa044c021003644ec0e1812d01da0174017841d000e0074045872d1dca0224653851d01be024c0c893d5275e06fc1ba40938a72024a044c021005e006c89d81c3025a022c395875901da147406f88a5031e224429c809a80bb006c02e8f2f0385017602e8089004200bc0bf812d011603b4395875910960aac28e80df04ea063c04dc145054d0176044801b083a008421d8007003a064404d81c3025a3bc406f872d0e4a1cac77287131cb61d647428c79097e41a402e81510ab24bec7c28c9481370074010801b2276467c15c815308563282049c3f311bd022600d843b1f95008600d80930136317c0588c5b0a720fcc0448020816302c40e18007072902c604d8c5f0126006c29f83ab01623134092854b209605447fd858718ad02c60b3873881370074629801b0136316c34390350fd61fc495587d518ae40ac02d8131024a070c3738c4c8137024c00e8c530036001c20e809b023202d40e1811b071a37e407680df016225a44b58341016e2592058c8d7069202c205ac081000e006c20e843b0136046418a853b09d612ec28d801b0a76107400e8b0d162210ec003919f23ae315c4c6822b1ad5026e00d841d012600745868b1108760204003809b0a76051c18a84eb0976146c4e791d70455026e049801d18a6070c1c6809b020e313204dc1c30036107400e80071bf2051407680df128e235c4a44093803a314c00d822d18aa024c62f86890712026c05a913b03860ee4291812f095e29dc2728a72816b315400e8c53189a047c25b80a905fe042c3c982108137315462f8689003a314c2f88c5b0d3e12b409e8515110a3e9c7ad409398aa00741168c53003610ec0498c4d016a316c04d900f0206059c29f8ffb131a27f205ac093189a315400e822d18a6006c003841d0a7244ec27d81c30d2a0e1c28e8007003a2a24539877b1d5e25bc05a8a648137024c6268c55003a08b46298c5b095a1a3404d81038386053c28b849881370074629801b02ce1b9c7fd801f18ae045c1df842b08124c8c3ca8c5c8127) (ReplayFast.packedGroup 6 0x110c3438aa7157e0dac0ee81e114a21634578400b934a25e44c3897f001626a2006c00308820714337800c80170d7419386d70015010600382d701ca03cc4c382d912fd007e0018267005e018400085fd04aa266c220806900121b4c2a39423000e010422180e30096007c16b80f30561012e00185fd284624ea020c6b90d8e05d48b7866f091647e434d86430cb9007e001802f000209542de80090da6151ca11800704ce11b422184c7095a038c4028771003e11443458475099e1f3c3d392a7249e0e4a00fc0032846099c4d38abd154a3b841ae8a4f03ba092a006c5ad0bb5002e2638805101a1dc4407824b056e09b2004c00304ce00bc03080090002180412a899b088201a4127902900d605c410b4009800600bca11800b01be003420f8009003e001c04b90b7025a00fc02094451ff611cc0a885a11f250106001850f02c6508c003921f0ae21cac85b8759030e0544019803f8416000a019cffb0005002e001802f00120034039850d00164864119903f05f20c22005c003001a00240178073087e1434266826700c201a481181710016416c8f3400b8006508c003841f0096058c2b88f690e5a1ca43b08f7b225a0132004c01d00060034133802f00c2508c00385bd08820954300899b00d2107c03d805d0a1a148428c802901c2019402d9023039a012c04381630ae247c4396872900160024020803f0e263dec856821f01720bf40194065803a000c00380e1097e107c22091850b5603b403d848f018e019447a405d803a000c22084bf230a16ac20f9423001a00bc076826700c2180412a899b00f601a400f850f000e037c03a8077091e031c02e8961045e058c2b88f51243e1a5439589750eb2063c1c08327050648e44b240778006016c81181cd02a2012c0b18571030e3aa490f4075800600bca1180df08820034076826700c2180412a899b00d23cf400e8003097e107c22091850b5601ec24780c7078e019602e8483045e25b2026c309054601942fb4033853e0d9200fc003001a00bca11801f028a03b40268075087e00cc001942301da01d421f805b11b2091c8bf92f504ce018403b40758006508c003807301c60a4a026c00304ce018422082550c02027c019899b0142267c0b8804c803f000c1338061003e05bc0b8807504aa1804127899b042e01aa03ac003003e05c40b7826700c201d421f92f522fe091c03bc99f0c0e011203ac003005e0034a11800700e6038c28e8596803f000c25f8ffb0d46044c00f80d1049e020a006c003005e059c1d99029000a050c006406b800601649f6406980060b04166816f0de501460018fc50de501361448287040208ba023ccff0c96340a022c20527523e7201ac6a7090607949ff40338006015c0b7809c8063007420584150aa2045c02385ae805f472c00140219c66000a00ec0810005004687185b680070044001813f08360074010823701c200d480b8307086e0fb408081b322d21cb439487271d8a00c40fb802f052a20d2018c003202e0c1c717833e805f000c21b84310066179c10685c303421a9c148401da4ae000a00dc559252d0046008800307f24af2008c00300223cc4003801d01da03842f9800280230074008801b008a07d200dc011000e006c021906d0069006e008801d01da001c071801b005e04b401a402f800604040de83f9000e00bc14084db003211cc01a874907d20c7410a83b5028a0fcc752895503dd00be003802b000604040de83f9083a156401a80750c163ba418e82150bc60fcc0f7401180360074262800300c63af41fd8559002207d41b98161032600d2008c0030b3a4a8401a801b00063af42ac859d08f20fec031801d083a131424180110a1e147428d817901820b941e583730d2212f40b093ab09dd004600183fb00c6006c00e84c5002204041b981d3058e05842f2806b05c9004600183fb1d7a167400e84c501be00c4270899908be0dcc017858f0b26004407e8a4d154609a41f38a8c806304b445e401b803a000c00d825b1e6216741fd832b2542120c28e8035025a2b3c27089e6803b000c026801d00363cc4195401d803a01340018031020206f2018c051000614ec20e81ad086e0fb4003845722da04047b9807700fa073a00ec04d00a2000c29d841d006210dc1f6845722da01440268031000614ec20e83ed086e115c0d6800700d20074302807700fb038428d86a70d523a744d54069835a001c07081ad000e07dc23c80030a7610741f6843708ae01dc74e848b00d2162c570407787da10dc1f283e3002e039a034c18912bd00c60bf8077006207e40348473000614ec20e85e7010e3c3c39687290d063b947bd92d71cde0c74067855901523af4157800680d3000c1fc853b083a45748ef80cf0ab207c2026c00307f2011402683d900a2000c2ce92a1000614ec31092a31e7e3af424180691d7a040485885930462023c03e40698a76051c16282610b264ffc03e404d87b20144001801b0b3a4a84001801b07f64a8c2f08483006a10ac79f80371d7a175428d8271058a0ca453d8f690462072c39280790f4e0132028c0030c120b840014045a02e001a017c00307fe14e4302845e8023018c00180ff0515000e0178221006a000c0778029027e06140bb834d083e004405e82cb010e1c943d38045254e058c08285570d42035c30681548023)) (q (ReplayFast.packedGroup 6 0x4042b385930b060754621898d002a00142f08045006a07dc0c8804d1a2100d668280351a0d01160028f4b1a1500560228d231a42349400a8256808b120c524403d800600141fc80130876106c22d85831886163c08080210b26495c003801b19d633b46788cf7005a07dc0218a4b007a1fac3f787a71d8a4bac24d806c807b00140108007003633b40099257219633da00dc01d0006004c20d843b008a006c1fc81010ace06848cd8e7f0532163c02081d50a1e17842c18c43131a00f403f891d124e1f2c0fb8493089a380200dc0450052004c2ac8f2106461cb4080801b252e370200dc00307f2040491b801b21e236ea00dc013008a3c8439680290035011692b8045000600146e580130ab2106c21d83f908b617842c18605188606442da8dc51d8208fa022c003000a106c21d804507f204040d08459053237cc0c8850f142e388a022c01d000600140098559083610ec1fc85670342116c14c81910082160c0ea8c43131a011401a8e16808b16cc3f580158d0e4314353888e8027000c21d841b07f2136c22d86050502005c2309257002a000c00288d91eee004a00ac003000a00543a84041803a000c42280bb0141004e00985a4805f0014115401391b23c42006c0051591002e79e8002800b000ca118007008a0014020800d005e012c47a4005800600340178013008202a40289423000e03840058005019e0fc4000841f096e00a446291d50e5a1ca417d8ee51ef60abc05c8473053a44b41ed84a702c60e9c0a3917b06a217441c940138006004c0064051800600340058827205101060018ffb02a20034411800a8047000c00e92f5087e0fbc2ab91fd18864614245857710c50036001802f000a003420980230016493c8bf84250466033c020400d80060034011c003000a00bca1180070046104c022d2a70f52305c00180050016508c0dc80068047000c002802f0016008c20f917f046621dc21180cf0089013635380350dc5012e425800a808b000ca118007001600a41b040418006508c003800b005210c404582dd0e5a1c4c7ff4023895a12dc2104013896e0036a118463000d002e017800300160014a1180070a0a004c29984b70c0e13cc006810f078d0036001800b0c0e13cc0098533001a0b7c2f0917f046626ec81f40138bfa002a006c0030046003492783c6801b008c00680050a0a099c030800302c60a5c2158013018e1222011c003000a1414a118007096e008c23183c68047000c005800d02c60014282853308620bfc7fd917f061e08cc13c8881017d0036001800b052e099c0308227001a010401183c710ea44d42c185911885010688080028047002c299800d000a141425b820f1e1a08cc30384f3010a094a006c003001617f404b400b8006002c1e39423000e4a9c3d4842b000a141425b83bf0f65002e001805b087e0014282829704ce01849278ffb22fe091c46c8533012e05ac77683ad096e0004005800d008a13ca006c00300b610fc35385e30451002e001805b087e143c29e84f30d4e178c4904009818e000a002c00304ce00bc0308005089e0004001800502ce079c96f8dd326a213f40a184070032008c0558251001a00241079395225a15a40cd848726d20ce40d140098006001427e823326a20294133802f00c2113c90780092846001c02083bf0086002c279853305be094c11a87f88017000c006800509fa08cc907935101a202940048dd31d4a0bec0b38267005e01842279423000e00a402083bf0086002c02580eb06a9012e35385e304a6283c57787f90a0243aa020c3f107260f6c1298803207d0036001800509fa4d4400c8167028609f40d180ab0352508c07882c304ce018405692df080e374c006800309fa09e413d9351004600640b3814304fa068c055942301e20bb40e882f701aa00246e98ea50649003626f867507960f5a005c0eb059d0016001800b000a00bc0399423000e003485b8096803f007427182ba800b000c8f38003000a002401785491ff605bc245905b0c2e188c00f869d028a062a00fc009005e152420f84fa8017000c00482550bfa002c02d85792046222c74985d68017000c00e8267005e018412a85fd133611040348005097e0024a118007003e012c2eb85db0af6102c026805100163f142478549008203b41d2855f0cb90146001804d0bfa09540048005097e007c025802f2846001c3db80418a921b1c020404d800617f412a84410012001425f801f0096176c2d6840b0bae266c13380610c7216347a8869d015a05141da82f31dba0a0a025cea50eda002a020c44309e642dc1c9401f800617f412a8009000a00bc4cd85490006007422084bf04ce0184791400ba5fa000a002c003005e0014001800b005e0024369854704ce018422082550bfa266c0348203003e175c2ed857b0816010415e83a505d21a7c0b184b111ed0106004826700c20b541cd814f03c5007e001826700c209542fe899b0012357400f83a5000609542fe899b050a06d4117403f8052023200fc0030cee099c03084411fd21abc2bd8050801b000c017803f00e5002e001802f00121b4c2a3826700c2508c00085bd088209542fe899b00d2007c83c800d0082462c005404180060024017800104aa17f400f800d2846151c369826700c2266c220806920f201042de800701c6036429085190852) (q (ReplayFast.packedGroup 6 0x38444880050012143487882f911e90026030800301ba03844488005025a0be40ad4005802607dc16f812d0009000e00b841f225a0054030800d0012000c0158017007211e400d84e102860104035801f015e0dec02c401b801a002400d802b003a14f426f804701064a3c02087510d79007623c801500c2003400480030056005c01c804100d6007c01280af00b2007401081a6804b009c0d24015883e005c896802b007a0154028800900c20214020801f035613840d14009801a005c030802d002a0094004402d802e00e4006806100b6002600180088057017c006801700c2004c0128003001200347af8061005603840ad802d00863b42016c061001a0fc4790872d1dca1c9c389802c804b405c2964017801a006c030801300c600940fb82df1e42405c39683db0e4e005400b807700ba15b402b82cf046610c42e2402580c203840068013004a005c027805321e2012c1f8402580c60184070802b001a006c20f801300ca009479080cf0e523a34762823300ce00ec02b4025801a006c00982df00a601cc019805f242608cc1e782730ab20092031c00d00c2004c03182df03ee0fbc029406381c2003438f90f107de0f6a030c031083e00dc1e980070b2600dc98a800d003600bc540403f807e001a001d0170005014e48b83c6809b17c4159404b8bce08ec01582730eee1de43b48ec51f8239da024c07f05e21f62020c2bf057a010200fc06301e1001e00f8006808b086c003403f8426001a01bc3fd000d00c601b8006805b49ac15440238be2004a00fc02d00f1006e16580128033009c0534013801a01240068013008a007c01f801b004e0064026807500da050c81289450046058c43c813900f614f44d94023801a004c022801f007e01b44a280ab003201d4812804d00c20a3c03d80470046178c3538aef090600c2024c0190001007e006801b001a006402680f70862213c41188c5077e054439680310e4e01a4119825301060fbc2f0936d00ed00660068013008a0124030808900960064045803e8033107c027806d028612fc08680530122006405683d709e216ac00f408b801a0224025801b01ee2314392928504fe00c2044c00d2836006a009c00d001e036c009804b026211dc8ca8a230fa5004e006800f00c605fc076800d003604b400780db11223bc43928e5b1d0a00fc0a28035112d0036009941b0019000e0ae8002800b00140624087800a0892042c0052695020e00280f881033b7c001407f800a0eea00ec01d06dd01f60028d1280f700140c840779886000a03acdd3000501ce8fe800280db4d44001406b800a434a034d0230005019696f800280bf45fc001405da46e000a02dc01d1e01016600e81ea80af3a54001405580b2000a028c0570005013e2208002809b001425c404b800a12ca024c0050949011e002860c808b00142224041800a097201fc005080100f604c8002806b00141164031800a0f0a016c04f0005009e0b38002804305b4001401b800a0a9200bc43f0005005602d80028027006c00680150042001c00b80130ab207dc23b826e8037000c00684c5002e04041fc84ad00363cf46218d050ada0ad200dc1010042011c003400d8006005c08083f9002a05fc01080070876006c0068d0301c63dcc07680951a0d003600180170042001c0fb801b07f200540bf80130ab2038c0768025022200346978b6b0c0a405c6908f3d188647f407d8d2d0b0a0f342f38adc801b000c00a80170042001c0fb80130ab2038c0128111005a0fe421d8f73001a48dc216400d800610ec1fc8f73002e009c2f8800c804f000c21d83f91ee6004c2ac8021000e005c0fb8025005a005413b838d0db634c2012c02d0eee1de43ae8d6e8037000c00b810107f2005401080070026156479087290e563b143ac801b246e00948dc80e3005249f40ed8e01025a02ca012c0291262076c6fe401b8006005c01080071e421cac3ac80130ab20c8c08083f9002a10ec070927d1c1204b47b980b31c15005e00280030026159c2b0810107f200540108007083610ec0ce801b03223dcc3028f8b0092143c07080171a1e009c09680251e7a47f47558d9b128a054401881b6802f0014001817f01da001c070804900aa00f4014914d1c4a1cac3ac818702a20d7c020803f08e60f4400b80a3000a0074014914d0e561f543948f7b0e4a01540bf80e1033a4e0c3428035008a08ac4a389710296166454a85cf12ed0116002811c8083000c0028e25005245343958759030e05443ea87250f720e040c8819d0ace158479e8c4323fa161423f8945095a4e0c0ab86830e021a948128507273610c46ce403d8006001402a80070056465406587cf0fa63cf47bd8d11006b07fc40f4027800a343c6f887991c2d006e013801b0d76004c00a817f0ab200d42a281c8806b00146888e23026a017a013c0050036004c08080150042001c2ac80271be634448b48523025a036c396872b1dca1d6412285b4804f000c002801d07f21aec0ce80130ace1584080801502fe00840038559083610ec2fd9237009203840768fc3043210641e88f51045600640138197010e11c4396848f1dca0b0416683bb0b72198c35a86830b35006e0028015003605fc0e0401b8bc6004c2ac8193002b495c00e80030876106c01e83f9233614fc02080131cfe0a6401080070036) (ReplayFast.packedGroup 4 0x6800700060014000808709e5001ea0d8005000611b40438000800b00340018009090215740078005006209ac0408037008a001a002c003001201f400286bb11de002c023400f8006002400980050d7610a4007838d01b6239402488968013004c2f880090022212428640118d0e004c2f881310a5e003c1c680db0022063a004c0030d0e004c2f88515095a134c00a85b7033e1fac01392ab00660f1a002c017000a0064011802926f20022002c00500320054004401980060024009819f003204c4256850d004e00cc1e383bf0856013200cc13b0013000c00486bb00fa122400d8163003a011c22588c1033e04b421480190d4e1ac449f401d8006007200dc003062e04e40fe869f1185002600180090036007600b800b80160662004c0030036122435d8047089621e4004816280371a1c08c8015802617c4782902a80130d0c08c80150011005e0188037007e00ba00ac0030a810026011891300e21b64499400580061a1c2444003801a000c03080dd01c2225c030800301c203742628005005e06ec01a831706960d0c19d8347115a227444d88990c6e19a40e38717105a1a3c35d86d90a922292002c02f0006018407080dd000a2244037871d182e002409682f900a500260308f210a190016001806101ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31211 : (runProg 6 (evenMask 217) (s31211,get4 s31211 0) p31211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h36 h38 h44 h47 h54 h70 h72 h74 h85 h98 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s31211 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1016,(R Z5221 u22 22),Z1016,Z1016⟩,⟨(R u37 Z1879 37),Z6489,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2894,Z7538,Z2894,Z2894⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4323 u22 22),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1248 u72 72),(R (R Z5469 u22 22) u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2172 44),Z6773,(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3155⟩,⟨⟨Z634,(R (R Z4823 u8 8) u72 72),Z634,Z634⟩,⟨(R u21 Z1461 21),Z5871,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u47 Z2395 47),(R Z6951 u70 70),(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3312⟩,⟨⟨Z783,Z4991,Z783,Z783⟩,⟨Z1606,Z6112,Z1606,Z1606⟩,⟨Z2646,Z7162,Z2646,Z2646⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z5327,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨Z1958,Z6569,Z1958,Z1958⟩,⟨(R u121 Z2938 121),Z7666,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4742 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u10 Z1321 10),(R Z5544 u36 36),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 Z2239 44),Z6820,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R Z3209 u118 118)⟩,⟨⟨(R u10 Z676 10),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1507,Z5986,Z1507,Z1507⟩,⟨(R u47 Z2444 47),(R Z7003 u70 70),(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3355⟩,⟨⟨Z822,Z5034,Z822,Z822⟩,⟨Z1641,Z6166,Z1641,Z1641⟩,⟨(R u116 Z2695 116),Z7345,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3979 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1161 21),Z5366,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z2000 101),Z6626,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2977 121),Z7785,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z4764 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1381 91),Z5737,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),Z6872,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3267⟩,⟨⟨Z700,(R (R Z4901 u8 8) u72 72),Z700,Z700⟩,⟨Z1539,(R Z6032 u70 70),Z1539,Z1539⟩,⟨(R (R Z2482 u108 108) u111 111),Z7067,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3415⟩,⟨⟨Z898,Z5081,Z898,Z898⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6302,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2824,Z7409,Z2824,Z2824⟩,Z3690⟩⟩,⟨⟨⟨Z139,Z4106,Z139,Z139⟩,⟨(R Z1198 u85 85),(R (R Z5433 u22 22) u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2063 u72 72),Z6732,(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u116 Z3096 116)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1400 27),Z5789,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2368,(R Z6921 u70 70),Z2368,Z2368⟩,Z3284⟩,⟨⟨(R u47 Z739 47),Z4939,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u27 Z1560 27),(R Z6067 u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 (R u98 Z2570 98) 116),Z7110,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,Z3495⟩,⟨⟨(R u27 Z954 27),Z5136,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1791,Z6366,Z1791,Z1791⟩,⟨Z2859,Z7462,Z2859,Z2859⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1025 116),Z5287,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1891 101),Z6498,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 Z2904 116),Z7555,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4575 u36 36),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1252 u72 72),(R Z5474 u22 22),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R Z2217 u108 108) u111 111),Z6781,(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,(R u54 Z3173 54)⟩,⟨⟨(R Z642 u5 5),(R (R (R Z4828 u8 8) u36 36) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1477,Z5919,Z1477,Z1477⟩,⟨(R u47 Z2404 47),(R Z6971 u70 70),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3316⟩,⟨⟨Z800,Z5011,Z800,Z800⟩,⟨Z1621,Z6126,Z1621,Z1621⟩,⟨(R u116 Z2678 116),Z7298,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5340,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u37 Z1962 37),Z6577,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2943 121),Z7697,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4747 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1351,Z5599,Z1351,Z1351⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6828,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3233⟩,⟨⟨Z680,(R (R (R Z4866 u8 8) u36 36) u72 72),Z680,Z680⟩,⟨Z1516,Z5996,Z1516,Z1516⟩,⟨(R u44 Z2448 44),(R Z7014 u70 70),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3375⟩,⟨⟨(R Z827 u72 72),Z5040,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1647,Z6246,Z1647,Z1647⟩,⟨(R u116 Z2699 116),Z7362,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4007 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1168,(R Z5374 u36 36),Z1168,Z1168⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6712,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2982 121),Z7807,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4770 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1385 91),Z5750,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2339,(R Z6886 u70 70),Z2339,Z2339⟩,Z3271⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4910,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1544,(R Z6044 u70 70),Z1544,Z1544⟩,⟨(R (R Z2486 u108 108) u111 111),Z7074,(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩,Z3441⟩,⟨⟨Z913,(R Z5090 u22 22),Z913,Z913⟩,⟨(R u98 Z1752 98),Z6318,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2833,Z7428,Z2833,Z2833⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4131 u22 22),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1206,(R Z5441 u22 22),Z1206,Z1206⟩,⟨(R u121 Z2100 121),Z6737,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z3112 57)⟩,⟨⟨Z608,(R (R (R Z4805 u8 8) u22 22) u72 72),Z608,Z608⟩,⟨(R u91 Z1421 91),Z5819,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2376,(R Z6930 u70 70),Z2376,Z2376⟩,Z3295⟩,⟨⟨Z753,(R Z4955 u22 22),Z753,Z753⟩,⟨(R u27 Z1571 27),(R Z6077 u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 (R u98 Z2583 98) 116),Z7119,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,Z3519⟩,⟨⟨(R u91 Z971 91),(R Z5153 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1815 u97 97),Z6372,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2867,Z7478,Z2867,Z2867⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1029,(R Z5313 u22 22),Z1029,Z1029⟩,⟨(R u101 Z1896 101),Z6503,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2930 121),Z7637,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4733 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5487 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2224 44),Z6791,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3187⟩,⟨⟨Z666,(R (R Z4852 u8 8) u72 72),Z666,Z666⟩,⟨(R Z1495 u85 85),(R Z5956 u70 70),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u47 (R u44 Z2436 44) 47),(R Z6980 u70 70),(R u47 (R u44 Z2436 44) 47),(R u47 (R u44 Z2436 44) 47)⟩,Z3325⟩,⟨⟨Z804,(R Z5018 u36 36),Z804,Z804⟩,⟨Z1628,Z6136,Z1628,Z1628⟩,⟨(R u116 Z2685 116),Z7312,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1147 u70 70) u118 118),Z5350,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6598,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u57 Z2950 57),Z7706,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z471 10),(R (R Z4751 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1357 u74 74),(R Z5709 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2284 37),Z6838,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u10 Z684 10),(R (R Z4882 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1526 u22 22),Z6000,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u44 Z2452 44),(R Z7036 u70 70),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3382⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5058 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1651,Z6261,Z1651,Z1651⟩,⟨(R u54 Z2764 54),Z7375,(R u54 Z2764 54),(R u54 Z2764 54)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4018 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1182,Z5401,Z1182,Z1182⟩,⟨Z2042,(R Z6717 u70 70),Z2042,Z2042⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z554 91),(R (R Z4783 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),(R Z5764 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),(R Z6892 u70 70),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3275⟩,⟨⟨Z724,Z4917,Z724,Z724⟩,⟨Z1549,(R Z6048 u70 70),Z1549,Z1549⟩,⟨(R u121 Z2519 121),Z7083,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3449⟩,⟨⟨Z930,(R Z5100 u22 22),Z930,Z930⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6326,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2851,Z7436,Z2851,Z2851⟩,Z3743⟩⟩,⟨⟨⟨Z175,Z4218,Z175,Z175⟩,⟨(R Z1223 u22 22),(R (R Z5454 u22 22) u36 36),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R Z2112 u97 97),Z6746,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R (R Z4810 u8 8) u22 22) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1426 91),Z5845,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2380,(R Z6937 u70 70),Z2380,Z2380⟩,Z3303⟩,⟨⟨Z764,(R Z4962 u22 22),Z764,Z764⟩,⟨(R u91 Z1585 91),(R Z6093 u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2616 u52 52),Z7137,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3536⟩,⟨⟨Z985,Z5171,Z985,Z985⟩,⟨(R u98 Z1848 98),Z6450,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u54 Z2874 54),Z7506,(R u54 Z2874 54),(R u54 Z2874 54)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1034 116),(R (R Z5317 u22 22) u36 36),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6526,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨(R u121 Z2934 121),Z7658,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z343,(R (R Z4738 u8 8) u72 72),Z343,Z343⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5506 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2230 44),Z6798,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3203⟩,⟨⟨Z671,(R (R Z4858 u8 8) u72 72),Z671,Z671⟩,⟨Z1501,Z5970,Z1501,Z1501⟩,⟨(R u47 (R u44 Z2440 44) 47),(R Z6986 u70 70),(R u47 (R u44 Z2440 44) 47),(R u47 (R u44 Z2440 44) 47)⟩,Z3341⟩,⟨⟨Z810,Z5029,Z810,Z810⟩,⟨Z1632,Z6140,Z1632,Z1632⟩,⟨(R u116 Z2689 116),Z7335,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3604⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3890,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u21 Z1151 21),Z5361,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1987 101),Z6607,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2973 121),Z7732,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z4757 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u27 Z1377 27),Z5731,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2294 37),Z6855,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u10 Z688 10),(R (R Z4888 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1531,Z6026,Z1531,Z1531⟩,⟨Z2475,Z7059,Z2475,Z2475⟩,Z3388⟩,⟨⟨(R Z878 u85 85),(R Z5073 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1656,Z6270,Z1656,Z1656⟩,⟨(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z7399,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4035 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1194,(R (R Z5421 u22 22) u36 36),Z1194,Z1194⟩,⟨(R Z2059 u72 72),(R Z6723 u70 70),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u44 Z574 44),(R (R Z4788 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1395 27),(R Z5771 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2356,(R Z6900 u70 70),Z2356,Z2356⟩,Z3280⟩,⟨⟨(R u47 Z731 47),(R Z4927 u36 36),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1553,(R Z6056 u70 70),Z1553,Z1553⟩,⟨Z2541,Z7093,Z2541,Z2541⟩,Z3472⟩,⟨⟨Z934,Z5115,Z934,Z934⟩,⟨Z1765,Z6346,Z1765,Z1765⟩,⟨Z2855,Z7453,Z2855,Z2855⟩,Z3749⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4267,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1231,(R Z5463 u22 22),Z1231,Z1231⟩,⟨(R u98 Z2148 98),Z6767,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z3143 121)⟩,⟨⟨Z621,(R (R Z4815 u8 8) u72 72),Z621,Z621⟩,⟨Z1446,Z5850,Z1446,Z1446⟩,⟨(R u47 Z2388 47),(R Z6945 u70 70),(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3307⟩,⟨⟨(R Z774 u111 111),Z4972,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u91 Z1592 91),(R Z6100 u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2626 116),Z7146,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3547⟩,⟨⟨Z1003,Z5189,Z1003,Z1003⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6462,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 Z2890 116),Z7521,(R u116 Z2890 116),(R u116 Z2890 116)⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1019 116),(R Z5269 u36 36),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1882 37),Z6490,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2895,Z7540,Z2895,Z2895⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4342 u22 22),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1249,(R (R Z5470 u22 22) u36 36),Z1249,Z1249⟩,⟨(R u47 (R u44 Z2175 44) 47),Z6777,(R u47 (R u44 Z2175 44) 47),(R u47 (R u44 Z2175 44) 47)⟩,Z3158⟩,⟨⟨Z637,(R (R Z4824 u8 8) u72 72),Z637,Z637⟩,⟨(R u21 Z1467 21),(R Z5879 u70 70),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u47 Z2398 47),(R Z6953 u70 70),(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3313⟩,⟨⟨Z787,Z4998,Z787,Z787⟩,⟨Z1614,Z6114,Z1614,Z1614⟩,⟨(R u116 Z2674 116),Z7172,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z5328,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u37 Z1959 37),Z6570,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2940 121),Z7676,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z352,(R (R Z4743 u8 8) u72 72),Z352,Z352⟩,⟨(R u10 Z1324 10),Z5559,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2242 44),Z6821,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u10 Z677 10),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1510,Z5993,Z1510,Z1510⟩,⟨(R u47 Z2445 47),(R Z7007 u70 70),(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3359⟩,⟨⟨(R Z824 u72 72),Z5035,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1642,Z6234,Z1642,Z1642⟩,⟨(R u116 Z2696 116),Z7347,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3982 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1163 21),Z5370,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2011,Z6666,Z2011,Z2011⟩,⟨(R u121 Z2978 121),Z7786,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z4766 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1382 91),Z5747,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),Z6873,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3268⟩,⟨⟨Z701,(R (R Z4902 u8 8) u72 72),Z701,Z701⟩,⟨Z1540,(R Z6038 u70 70),Z1540,Z1540⟩,⟨(R (R Z2483 u108 108) u111 111),Z7068,(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,Z3417⟩,⟨⟨(R Z904 u22 22),Z5085,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6314,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2827 u53 53),Z7423,(R Z2827 u53 53),(R Z2827 u53 53)⟩,Z3691⟩⟩,⟨⟨⟨Z141,Z4107,Z141,Z141⟩,⟨Z1199,(R Z5435 u22 22),Z1199,Z1199⟩,⟨(R u57 Z2076 57),Z6733,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1401 27),Z5793,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2369,(R Z6923 u70 70),Z2369,Z2369⟩,Z3285⟩,⟨⟨(R u47 Z744 47),Z4940,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u27 Z1564 27),(R Z6068 u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2571 116),Z7112,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3508⟩,⟨⟨(R u91 Z964 91),Z5139,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1812 u97 97),Z6369,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u54 Z2861 54),Z7466,(R u54 Z2861 54),(R u54 Z2861 54)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3830,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1026,Z5288,Z1026,Z1026⟩,⟨(R u101 Z1892 101),Z6500,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2905,Z7566,Z2905,Z2905⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4659,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R Z1253 u72 72),(R Z5478 u22 22),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2219 u108 108) u111 111),Z6784,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,(R u54 Z3175 54)⟩,⟨⟨(R Z643 u5 5),(R (R Z4831 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1483,(R Z5953 u70 70),Z1483,Z1483⟩,⟨(R u47 Z2406 47),(R Z6973 u70 70),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3317⟩,⟨⟨(R Z801 u8 8),(R Z5013 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1622,Z6133,Z1622,Z1622⟩,⟨(R u116 Z2680 116),Z7299,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3876,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z5341,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6579,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u121 Z2944 121),Z7699,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4748 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1354 u74 74),(R Z5610 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2276,Z6830,Z2276,Z2276⟩,Z3239⟩,⟨⟨Z681,(R (R (R Z4867 u8 8) u36 36) u72 72),Z681,Z681⟩,⟨Z1519,Z5997,Z1519,Z1519⟩,⟨Z2449,(R Z7015 u70 70),Z2449,Z2449⟩,Z3376⟩,⟨⟨(R Z828 u72 72),Z5041,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1648,Z6248,Z1648,Z1648⟩,⟨(R u101 Z2738 101),Z7364,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1173,(R Z5379 u36 36),Z1173,Z1173⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6713 u70 70),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7817,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4772 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),Z5751,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2341,(R Z6887 u70 70),Z2341,Z2341⟩,Z3272⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4912,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1546,(R Z6045 u70 70),Z1546,Z1546⟩,⟨(R Z2487 u108 108),Z7076,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3443⟩,⟨⟨Z922,(R Z5091 u22 22),Z922,Z922⟩,⟨(R u98 Z1753 98),Z6319,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2839,Z7432,Z2839,Z2839⟩,Z3727⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4147,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1208,(R Z5443 u22 22),Z1208,Z1208⟩,⟨(R u121 Z2102 121),Z6739,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z612 u74 74),(R (R (R Z4806 u8 8) u22 22) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1422 91),Z5820,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2377,(R Z6932 u70 70),Z2377,Z2377⟩,Z3298⟩,⟨⟨Z755,(R Z4957 u22 22),Z755,Z755⟩,⟨(R u27 Z1572 27),(R Z6078 u70 70),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u98 Z2587 98),Z7120,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3521⟩,⟨⟨(R u91 Z973 91),Z5161,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1817 u97 97),Z6378,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2868,Z7488,Z2868,Z2868⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 Z1031 116),(R Z5314 u22 22),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1897 101),Z6504,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2931 121),Z7642,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4734 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5488 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2226 44),Z6792,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3194⟩,⟨⟨Z668,(R (R Z4855 u8 8) u72 72),Z668,Z668⟩,⟨(R Z1498 u85 85),Z5958,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u47 Z2437 47),(R Z6981 u70 70),(R u47 Z2437 47),(R u47 Z2437 47)⟩,Z3326⟩,⟨⟨Z806,Z5021,Z806,Z806⟩,⟨Z1629,Z6137,Z1629,Z1629⟩,⟨(R u116 Z2686 116),Z7314,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3598⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3882,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1148,Z5352,Z1148,Z1148⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6600,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u57 Z2951 57),Z7710,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z472 10),(R (R Z4752 u8 8) u72 72),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1358 u74 74),(R Z5710 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2285 37),Z6848,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3259⟩,⟨⟨Z685,(R (R Z4885 u8 8) u72 72),Z685,Z685⟩,⟨Z1528,Z6006,Z1528,Z1528⟩,⟨(R u44 Z2453 44),Z7053,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3384⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5065,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1652,Z6262,Z1652,Z1652⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z7376,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4022 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1183,Z5415,Z1183,Z1183⟩,⟨Z2045,(R Z6719 u70 70),Z2045,Z2045⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),(R Z5765 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2353 u38 38),(R Z6893 u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3277⟩,⟨⟨Z726,Z4919,Z726,Z726⟩,⟨Z1550,(R Z6053 u70 70),Z1550,Z1550⟩,⟨(R u121 Z2523 121),Z7086,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3469⟩,⟨⟨Z931,(R Z5101 u22 22),Z931,Z931⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6327,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2852,Z7438,Z2852,Z2852⟩,Z3745⟩⟩,⟨⟨⟨Z181,Z4226,Z181,Z181⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5457 u22 22),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2117,Z6747,Z2117,Z2117⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4811 u8 8) u22 22) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1427 91),Z5847,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2381,(R Z6938 u70 70),Z2381,Z2381⟩,Z3304⟩,⟨⟨Z771,(R Z4963 u22 22),Z771,Z771⟩,⟨(R u91 Z1586 91),(R Z6094 u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2618 u52 52),Z7139,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3539⟩,⟨⟨Z989,Z5174,Z989,Z989⟩,⟨(R u116 Z1850 116),Z6452,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u54 Z2875 54),Z7510,(R u54 Z2875 54),(R u54 Z2875 54)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1035 116),(R Z5320 u22 22),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 (R u98 Z1932 98) 101),Z6529,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨(R u121 Z2935 121),Z7659,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4739 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5507 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2233 44),Z6800,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R Z3205 u118 118)⟩,⟨⟨(R u10 Z672 10),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1503,Z5972,Z1503,Z1503⟩,⟨(R u47 (R u44 Z2441 44) 47),(R Z6990 u70 70),(R u47 (R u44 Z2441 44) 47),(R u47 (R u44 Z2441 44) 47)⟩,Z3351⟩,⟨⟨Z813,Z5030,Z813,Z813⟩,⟨Z1634,Z6146,Z1634,Z1634⟩,⟨(R u116 Z2690 116),Z7337,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3613⟩⟩,⟨⟨⟨Z88,(R (R Z3974 u8 8) u72 72),Z88,Z88⟩,⟨(R u21 Z1152 21),Z5362,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1988 101),Z6608,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2974 121),Z7770,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z4759 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1378 91),Z5734,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),Z6857,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3264⟩,⟨⟨(R u10 Z689 10),(R (R Z4898 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1534,(R Z6029 u70 70),Z1534,Z1534⟩,⟨Z2476,Z7060,Z2476,Z2476⟩,Z3390⟩,⟨⟨Z883,Z5075,Z883,Z883⟩,⟨Z1657,Z6272,Z1657,Z1657⟩,⟨(R u54 (R (R Z2779 u22 22) u38 38) 54),Z7402,(R u54 (R (R Z2779 u22 22) u38 38) 54),(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4051,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1195 u85 85),(R Z5423 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2060 u72 72),(R Z6725 u70 70),(R Z2060 u72 72),(R Z2060 u72 72)⟩,Z3052⟩,⟨⟨(R u10 Z576 10),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1396 27),(R Z5773 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2362,(R Z6917 u70 70),Z2362,Z2362⟩,Z3281⟩,⟨⟨Z732,Z4930,Z732,Z732⟩,⟨(R u27 Z1554 27),(R Z6058 u70 70),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u54 Z2548 54),Z7094,(R u54 Z2548 54),(R u54 Z2548 54)⟩,Z3475⟩,⟨⟨Z935,Z5116,Z935,Z935⟩,⟨(R Z1786 u36 36),Z6354,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2856,Z7455,Z2856,Z2856⟩,Z3750⟩⟩,⟨⟨⟨Z191,Z4271,Z191,Z191⟩,⟨Z1234,(R (R Z5465 u22 22) u36 36),Z1234,Z1234⟩,⟨(R u98 Z2160 98),Z6768,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z3144 121)⟩,⟨⟨Z622,(R (R (R Z4816 u8 8) u36 36) u72 72),Z622,Z622⟩,⟨Z1447,Z5851,Z1447,Z1447⟩,⟨(R u47 Z2389 47),(R Z6947 u70 70),(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3308⟩,⟨⟨(R Z775 u111 111),Z4978,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u91 Z1596 91),Z6106,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2627 116),Z7150,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3550⟩,⟨⟨Z1006,Z5206,Z1006,Z1006⟩,⟨(R u98 Z1857 98),Z6464,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u116 Z2891 116),Z7531,(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1021,(R Z5270 u36 36),Z1021,Z1021⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6491,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨(R u116 Z2902 116),Z7544,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4363 u22 22),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1250 u72 72),(R (R Z5472 u22 22) u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u47 (R u44 Z2177 44) 47),Z6778,(R u47 (R u44 Z2177 44) 47),(R u47 (R u44 Z2177 44) 47)⟩,(R u54 Z3166 54)⟩,⟨⟨(R Z639 u5 5),(R (R Z4825 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1470,Z5883,Z1470,Z1470⟩,⟨(R u47 Z2401 47),(R Z6957 u70 70),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3314⟩,⟨⟨(R Z798 u8 8),Z5003,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1616,Z6122,Z1616,Z1616⟩,⟨(R u116 Z2675 116),Z7293,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3574⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3873,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z5329,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6571,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u121 Z2941 121),Z7677,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z406,(R (R Z4744 u8 8) u72 72),Z406,Z406⟩,⟨Z1329,Z5569,Z1329,Z1329⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6823,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3211⟩,⟨⟨(R u10 Z678 10),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1512,Z5994,Z1512,Z1512⟩,⟨(R u44 Z2446 44),(R Z7008 u70 70),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3372⟩,⟨⟨(R Z825 u72 72),Z5038,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1643,Z6236,Z1643,Z1643⟩,⟨(R u116 Z2697 116),Z7351,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z3991 u8 8) u22 22) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1164 21),Z5371,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6670,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u121 Z2980 121),Z7796,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4767 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z5748,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2329,Z6883,Z2329,Z2329⟩,Z3269⟩,⟨⟨Z707,(R (R Z4903 u8 8) u72 72),Z707,Z707⟩,⟨Z1541,(R Z6040 u70 70),Z1541,Z1541⟩,⟨(R (R Z2484 u108 108) u111 111),Z7070,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,Z3418⟩,⟨⟨(R Z906 u22 22),Z5086,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u98 Z1750 98),Z6316,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2829 u53 53),Z7425,(R Z2829 u53 53),(R Z2829 u53 53)⟩,Z3692⟩⟩,⟨⟨⟨Z149,Z4123,Z149,Z149⟩,⟨(R Z1200 u85 85),(R Z5436 u22 22),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2093 121),Z6734,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1402 27),Z5795,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2371,(R Z6924 u70 70),Z2371,Z2371⟩,Z3292⟩,⟨⟨Z751,(R Z4953 u22 22),Z751,Z751⟩,⟨(R u27 Z1566 27),(R Z6070 u70 70),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u98 Z2577 98),Z7116,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3510⟩,⟨⟨(R u91 Z967 91),Z5146,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1813 u97 97),Z6370,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u54 Z2862 54),Z7467,(R u54 Z2862 54),(R u54 Z2862 54)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3832,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1027,Z5291,Z1027,Z1027⟩,⟨(R u101 Z1893 101),Z6501,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2909 u118 118),Z7634,(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨Z300,Z4719,Z300,Z300⟩,⟨Z1254,(R Z5481 u22 22),Z1254,Z1254⟩,⟨(R Z2220 u108 108),Z6785,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u54 Z3178 54)⟩,⟨⟨Z647,(R (R Z4842 u8 8) u72 72),Z647,Z647⟩,⟨Z1489,(R Z5954 u70 70),Z1489,Z1489⟩,⟨(R u47 Z2407 47),(R Z6974 u70 70),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3319⟩,⟨⟨(R Z802 u8 8),(R Z5014 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1626,Z6134,Z1626,Z1626⟩,⟨(R u116 Z2682 116),Z7301,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z5345,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u37 Z1970 37),Z6594,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2945 121),Z7703,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4749 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,Z5655,Z1355,Z1355⟩,⟨(R u47 (R u37 Z2278 37) 47),Z6831,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,Z3246⟩,⟨⟨(R u10 Z682 10),(R (R Z4876 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1521 u22 22),Z5998,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2450,(R Z7025 u70 70),Z2450,Z2450⟩,Z3378⟩,⟨⟨(R Z829 u72 72),Z5052,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1649,Z6250,Z1649,Z1649⟩,⟨(R u101 Z2740 101),Z7368,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4011 u8 8) u36 36) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1180,Z5390,Z1180,Z1180⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z6715 u70 70),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7842,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4776 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),(R Z5757 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,(R Z6889 u70 70),Z2345,Z2345⟩,Z3273⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4913,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1547,(R Z6046 u70 70),Z1547,Z1547⟩,⟨(R u57 Z2490 57),Z7080,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3446⟩,⟨⟨Z925,(R Z5094 u22 22),Z925,Z925⟩,⟨(R u98 Z1758 98),Z6320,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2841,Z7433,Z2841,Z2841⟩,Z3729⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4175,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1210,(R (R Z5444 u22 22) u36 36),Z1210,Z1210⟩,⟨(R u121 Z2106 121),Z6740,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3124 57)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R (R Z4807 u8 8) u22 22) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1423 91),Z5822,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2378,(R Z6934 u70 70),Z2378,Z2378⟩,Z3299⟩,⟨⟨Z758,(R Z4958 u22 22),Z758,Z758⟩,⟨(R u91 Z1580 91),(R Z6079 u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,Z7126,Z2594,Z2594⟩,Z3524⟩,⟨⟨(R u91 Z979 91),Z5165,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 Z1845 98),Z6394,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2869,Z7503,Z2869,Z2869⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3841,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1032,(R Z5315 u22 22),Z1032,Z1032⟩,⟨(R u101 Z1901 101),Z6510,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),Z7652,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4735 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5493 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2227 44),Z6794,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3196⟩,⟨⟨Z669,(R (R Z4856 u8 8) u72 72),Z669,Z669⟩,⟨(R Z1499 u85 85),Z5960,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u47 Z2438 47),(R Z6983 u70 70),(R u47 Z2438 47),(R u47 Z2438 47)⟩,Z3327⟩,⟨⟨Z807,Z5022,Z807,Z807⟩,⟨Z1630,Z6138,Z1630,Z1630⟩,⟨(R u116 Z2687 116),Z7318,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1149 21),Z5356,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1974 37),Z6605,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2952 57),Z7711,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u10 Z475 10),(R (R Z4754 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1363 27),(R Z5714 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6850,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,(R Z3260 u111 111)⟩,⟨⟨Z686,(R (R Z4886 u8 8) u72 72),Z686,Z686⟩,⟨Z1529,Z6022,Z1529,Z1529⟩,⟨(R u44 Z2454 44),Z7056,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3385⟩,⟨⟨(R u65 Z859 65),Z5066,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1653,Z6263,Z1653,Z1653⟩,⟨(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),Z7386,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4026 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1184,Z5416,Z1184,Z1184⟩,⟨Z2054,(R Z6720 u70 70),Z2054,Z2054⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z565,(R (R Z4785 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1393 91),(R Z5767 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2354 u38 38),(R Z6895 u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3278⟩,⟨⟨Z727,Z4920,Z727,Z727⟩,⟨Z1551,(R Z6054 u70 70),Z1551,Z1551⟩,⟨(R u121 Z2525 121),Z7087,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3470⟩,⟨⟨Z932,(R Z5105 u36 36),Z932,Z932⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6342,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2853,Z7442,Z2853,Z2853⟩,Z3746⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4239,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5461 u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u44 Z2129 44),Z6764,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R (R Z4812 u8 8) u22 22) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1428 91),Z5848,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u47 Z2383 47),(R Z6940 u70 70),(R u47 Z2383 47),(R u47 Z2383 47)⟩,Z3305⟩,⟨⟨(R Z772 u111 111),(R Z4964 u22 22),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u91 Z1590 91),(R Z6096 u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2621 116),Z7143,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3545⟩,⟨⟨Z992,Z5176,Z992,Z992⟩,⟨Z1851,Z6458,Z1851,Z1851⟩,⟨Z2879,Z7513,Z2879,Z2879⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1036,(R Z5325 u22 22),Z1036,Z1036⟩,⟨(R u101 Z1933 101),Z6531,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u121 Z2936 121),Z7661,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4740 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1307,(R Z5508 u22 22),Z1307,Z1307⟩,⟨(R u44 Z2235 44),Z6804,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3206 u118 118)⟩,⟨⟨Z673,(R (R (R Z4860 u8 8) u36 36) u72 72),Z673,Z673⟩,⟨Z1504,Z5974,Z1504,Z1504⟩,⟨(R u47 (R u44 Z2442 44) 47),(R Z6991 u70 70),(R u47 (R u44 Z2442 44) 47),(R u47 (R u44 Z2442 44) 47)⟩,Z3352⟩,⟨⟨Z815,Z5032,Z815,Z815⟩,⟨Z1635,Z6162,Z1635,Z1635⟩,⟨(R u116 Z2692 116),Z7341,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3975 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,(R Z5363 u36 36),Z1158,Z1158⟩,⟨(R u101 Z1996 101),Z6622,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2975 121),Z7774,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z4760 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1379 91),Z5735,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),Z6861,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3265⟩,⟨⟨(R u10 Z690 10),(R (R Z4899 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1535,(R Z6030 u70 70),Z1535,Z1535⟩,⟨Z2477,Z7062,Z2477,Z2477⟩,Z3412⟩,⟨⟨Z885,Z5076,Z885,Z885⟩,⟨Z1658,Z6286,Z1658,Z1658⟩,⟨Z2806,Z7403,Z2806,Z2806⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4054,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1196 u85 85),(R Z5431 u22 22),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2061 u72 72),(R Z6729 u70 70),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u10 Z577 10),(R (R Z4795 u8 8) u72 72),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u27 Z1398 27),(R Z5783 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2366,(R Z6918 u70 70),Z2366,Z2366⟩,Z3282⟩,⟨⟨(R u47 Z733 47),Z4933,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u27 Z1558 27),(R Z6065 u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u54 Z2559 54),Z7107,(R u54 Z2559 54),(R u54 Z2559 54)⟩,Z3489⟩,⟨⟨(R u27 Z941 27),Z5125,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1787 u36 36),Z6356,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2857,Z7459,Z2857,Z2857⟩,Z3752⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4303,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1236,(R (R Z5466 u22 22) u36 36),Z1236,Z1236⟩,⟨(R (R Z2166 u74 74) u108 108),Z6770,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z628,(R (R Z4819 u8 8) u72 72),Z628,Z628⟩,⟨(R u21 Z1449 21),Z5869,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u47 Z2392 47),(R Z6948 u70 70),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3310⟩,⟨⟨(R Z776 u111 111),Z4980,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u91 Z1597 91),Z6108,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2630 116),Z7151,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3564⟩,⟨⟨(R Z1011 u52 52),(R Z5214 u22 22),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6470,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u116 Z2892 116),Z7533,(R u116 Z2892 116),(R u116 Z2892 116)⟩,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 Z1022 116),(R Z5274 u36 36),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1889 101),Z6492,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u116 Z2903 116),Z7545,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4539,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1251 u72 72),(R Z5473 u22 22),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2179 44),Z6779,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u54 Z3172 54)⟩,⟨⟨(R Z640 u5 5),(R (R Z4826 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1476,Z5907,Z1476,Z1476⟩,⟨(R u47 Z2403 47),(R Z6958 u70 70),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3315⟩,⟨⟨(R Z799 u8 8),Z5005,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1620,Z6124,Z1620,Z1620⟩,⟨(R u116 Z2677 116),Z7295,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3575⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z1132,Z5338,Z1132,Z1132⟩,⟨(R u37 Z1961 37),Z6572,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2942 121),Z7687,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4745 u8 8) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1344,Z5570,Z1344,Z1344⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6827,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u47 Z3219 47)⟩,⟨⟨Z679,(R (R (R Z4865 u8 8) u36 36) u72 72),Z679,Z679⟩,⟨Z1513,Z5995,Z1513,Z1513⟩,⟨(R u44 Z2447 44),(R Z7010 u70 70),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3373⟩,⟨⟨Z826,Z5039,Z826,Z826⟩,⟨Z1646,Z6238,Z1646,Z1646⟩,⟨(R u116 Z2698 116),Z7352,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3999 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,Z5372,Z1167,Z1167⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6710,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2981 121),Z7806,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R (R Z4769 u8 8) u22 22) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z5749,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2333,(R Z6885 u70 70),Z2333,Z2333⟩,Z3270⟩,⟨⟨Z713,(R Z4906 u22 22),Z713,Z713⟩,⟨Z1543,(R Z6042 u70 70),Z1543,Z1543⟩,⟨(R Z2485 u111 111),Z7073,(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3420⟩,⟨⟨(R Z908 u22 22),(R Z5089 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u98 Z1751 98),Z6317,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R Z2830 u53 53),Z7426,(R Z2830 u53 53),(R Z2830 u53 53)⟩,Z3694⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4127,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1201,(R Z5440 u22 22),Z1201,Z1201⟩,⟨(R u121 Z2096 121),Z6736,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3111 57)⟩,⟨⟨Z596,(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),Z596,Z596⟩,⟨(R u27 Z1404 27),Z5799,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,(R Z6926 u70 70),Z2374,Z2374⟩,Z3294⟩,⟨⟨Z752,(R Z4954 u22 22),Z752,Z752⟩,⟨(R u27 Z1570 27),(R Z6072 u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 (R u98 Z2581 98) 116),Z7117,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,Z3517⟩,⟨⟨(R u91 Z970 91),(R Z5149 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1814 u97 97),Z6371,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u54 Z2863 54),Z7477,(R u54 Z2863 54),(R u54 Z2863 54)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1028 116),Z5309,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1895 101),Z6502,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2929 57),Z7635,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z317,Z4731,Z317,Z317⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5485 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2221 u108 108) u111 111),Z6787,(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,Z3181⟩,⟨⟨Z665,(R (R (R Z4849 u8 8) u36 36) u72 72),Z665,Z665⟩,⟨(R Z1494 u85 85),(R Z5955 u70 70),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2435,(R Z6976 u70 70),Z2435,Z2435⟩,Z3321⟩,⟨⟨(R Z803 u8 8),(R Z5017 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1627,Z6135,Z1627,Z1627⟩,⟨(R u116 Z2684 116),Z7305,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3880,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z5349,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u37 Z1971 37),Z6596,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2947 57),Z7704,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4750 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1356 u74 74),Z5660,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2281 37),Z6837,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3252⟩,⟨⟨(R u10 Z683 10),(R (R Z4879 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1524 u22 22),Z5999,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2451,(R Z7026 u70 70),Z2451,Z2451⟩,Z3380⟩,⟨⟨Z830,Z5053,Z830,Z830⟩,⟨Z1650,Z6258,Z1650,Z1650⟩,⟨(R (R Z2748 u85 85) u118 118),Z7371,(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4014 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1181,Z5400,Z1181,Z1181⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6716 u70 70),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z548 91),(R (R Z4777 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),(R Z5761 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2350 u38 38),(R Z6890 u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3274⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4914,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1548,(R Z6047 u70 70),Z1548,Z1548⟩,⟨(R u121 Z2516 121),Z7081,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3447⟩,⟨⟨Z927,(R Z5095 u22 22),Z927,Z927⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6325,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2847,Z7435,Z2847,Z2847⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4202,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1219,(R Z5452 u22 22),Z1219,Z1219⟩,⟨(R u121 Z2109 121),Z6742,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R (R Z4809 u8 8) u22 22) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1424 91),Z5834,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2379,(R Z6935 u70 70),Z2379,Z2379⟩,Z3301⟩,⟨⟨Z761,(R Z4959 u22 22),Z761,Z761⟩,⟨(R u91 Z1584 91),(R Z6080 u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2606,Z7127,Z2606,Z2606⟩,Z3525⟩,⟨⟨(R u91 Z980 91),Z5169,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6398,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u54 Z2873 54),Z7504,(R u54 Z2873 54),(R u54 Z2873 54)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1033 116),(R Z5316 u22 22),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1902 101),Z6512,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2933 121),Z7654,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z326 u5 5),(R (R (R Z4736 u8 8) u22 22) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5505 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2229 44),Z6797,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3200⟩,⟨⟨Z670,(R (R Z4857 u8 8) u72 72),Z670,Z670⟩,⟨Z1500,Z5966,Z1500,Z1500⟩,⟨(R u47 Z2439 47),(R Z6984 u70 70),(R u47 Z2439 47),(R u47 Z2439 47)⟩,Z3339⟩,⟨⟨Z809,Z5026,Z809,Z809⟩,⟨Z1631,Z6139,Z1631,Z1631⟩,⟨(R u116 Z2688 116),Z7332,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3603⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3886,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u21 Z1150 21),Z5360,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1985 101),Z6606,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2953 57),Z7722,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 Z478 10),(R (R Z4755 u8 8) u72 72),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1364 27),Z5725,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6854,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,(R Z3262 u111 111)⟩,⟨⟨Z687,(R (R Z4887 u8 8) u72 72),Z687,Z687⟩,⟨Z1530,Z6024,Z1530,Z1530⟩,⟨Z2455,Z7057,Z2455,Z2455⟩,Z3386⟩,⟨⟨(R u65 Z866 65),Z5072,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1655,Z6264,Z1655,Z1655⟩,⟨(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),Z7397,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4027 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,Z5417,Z1193,Z1193⟩,⟨Z2058,(R Z6722 u70 70),Z2058,Z2058⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u10 Z566 10),(R (R Z4786 u8 8) u72 72),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1394,(R Z5770 u36 36),Z1394,Z1394⟩,⟨(R Z2355 u38 38),(R Z6899 u70 70),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3279⟩,⟨⟨(R u47 Z728 47),(R Z4922 u22 22),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1552,(R Z6055 u70 70),Z1552,Z1552⟩,⟨(R Z2537 u97 97),Z7089,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3471⟩,⟨⟨Z933,Z5113,Z933,Z933⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6344,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2854,Z7443,Z2854,Z2854⟩,Z3747⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4263,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5462 u22 22),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6765,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z3142 121)⟩,⟨⟨Z618,(R (R Z4813 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1430 91),Z5849,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 Z2385 47),(R Z6944 u70 70),(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3306⟩,⟨⟨(R Z773 u111 111),(R Z4965 u22 22),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u91 Z1591 91),(R Z6098 u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2623 116),Z7144,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3546⟩,⟨⟨Z1001,Z5177,Z1001,Z1001⟩,⟨(R u116 Z1854 116),Z6460,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2884 u52 52),Z7514,(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R Z5326 u22 22),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6532,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R u121 Z2937 121),Z7665,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z349 u72 72),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u10 Z1319 10),(R Z5543 u36 36),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u44 Z2236 44),Z6818,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R Z3208 u118 118)⟩,⟨⟨Z675,(R (R (R Z4861 u8 8) u36 36) u72 72),Z675,Z675⟩,⟨Z1506,Z5982,Z1506,Z1506⟩,⟨(R u47 Z2443 47),(R Z7001 u70 70),(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3353⟩,⟨⟨Z816,Z5033,Z816,Z816⟩,⟨Z1640,Z6164,Z1640,Z1640⟩,⟨(R u116 Z2694 116),Z7342,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3978 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1160 21),Z5364,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1997 101),Z6624,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2976 121),Z7775,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z483 10),(R (R Z4761 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1380 91),Z5736,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),Z6862,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3266⟩,⟨⟨Z691,(R (R Z4900 u8 8) u72 72),Z691,Z691⟩,⟨Z1536,(R Z6031 u70 70),Z1536,Z1536⟩,⟨Z2481,Z7066,Z2481,Z2481⟩,Z3413⟩,⟨⟨Z892,Z5077,Z892,Z892⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6294,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2811,Z7405,Z2811,Z2811⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4095,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1197 u85 85),(R Z5432 u22 22),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2062 u72 72),(R Z6730 u70 70),(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u116 Z3089 116)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4796 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1399 27),(R Z5784 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2367,(R Z6920 u70 70),Z2367,Z2367⟩,Z3283⟩,⟨⟨(R u47 Z737 47),(R Z4937 u22 22),(R u47 Z737 47),(R u47 Z737 47)⟩,⟨(R u27 Z1559 27),(R Z6066 u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2565 u34 34) u52 52),Z7109,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3491⟩,⟨⟨(R u27 Z945 27),Z5127,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1788 u36 36),Z6358,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2858,Z7460,Z2858,Z2858⟩,Z3754⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4307,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1240,(R (R Z5467 u22 22) u36 36),Z1240,Z1240⟩,⟨Z2170,Z6771,Z2170,Z2170⟩,(R u121 Z3150 121)⟩,⟨⟨Z631,(R (R Z4822 u8 8) u72 72),Z631,Z631⟩,⟨(R u21 Z1455 21),Z5870,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u47 Z2394 47),(R Z6950 u70 70),(R u47 Z2394 47),(R u47 Z2394 47)⟩,Z3311⟩,⟨⟨Z777,Z4984,Z777,Z777⟩,⟨(R u91 Z1598 91),Z6110,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,Z7161,Z2639,Z2639⟩,Z3566⟩,⟨⟨(R Z1014 u52 52),(R Z5215 u22 22),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1863 116),Z6486,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2893,Z7537,Z2893,Z2893⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31211 ok31211)
